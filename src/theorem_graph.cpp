#include "albf/theorem_graph.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <unordered_set>
#include <utility>

namespace albf {
namespace {

constexpr double default_absolute_tolerance = 1e-12;
constexpr double default_relative_tolerance = 1e-10;

[[nodiscard]] std::uint64_t splitmix64(std::uint64_t value) noexcept {
    value += UINT64_C(0x9e3779b97f4a7c15);
    value = (value ^ (value >> 30U)) * UINT64_C(0xbf58476d1ce4e5b9);
    value = (value ^ (value >> 27U)) * UINT64_C(0x94d049bb133111eb);
    return value ^ (value >> 31U);
}

[[nodiscard]] CanonicalValue canonical_atom(
    std::uint64_t seed, TheoremEdgeId edge, std::uint64_t lane,
    bool enable_runtime_proof_collision_shadow) {
    const std::uint64_t id = static_cast<std::uint64_t>(edge);
    CanonicalValue result{
        0, splitmix64(seed ^ splitmix64(id + lane))};
#if ALBF_ENABLE_RUNTIME_PROOF_CHECKS
    if (enable_runtime_proof_collision_shadow) {
        result.proof_shadow_active = true;
        result.proof_shadow_high = splitmix64(
            seed ^ splitmix64(id + lane) ^
            UINT64_C(0x3c6ef372fe94f82b));
        result.proof_shadow_low = splitmix64(
            seed ^ splitmix64(id + lane) ^
            UINT64_C(0xa54ff53a5f1d36f1));
    }
#else
    (void)enable_runtime_proof_collision_shadow;
#endif
    return result;
}

[[nodiscard]] CanonicalSignature sum_signatures(
    const std::vector<TheoremEdgeId>& path,
    const std::vector<TheoremEdgeRecord>& edges) {
    CanonicalSignature result = canonical_zero_signature();
    for (const TheoremEdgeId id : path) {
        if (id >= edges.size()) {
            throw std::out_of_range(
                "canonical path references a nonexistent edge");
        }
        result = canonical_signature_add(
            result, edges[id].canonical_signature);
    }
    return result;
}

[[nodiscard]] NegativeHopClass class_from_weight(double weight) noexcept {
    return weight < 0.0 ? NegativeHopClass::Negative
                        : NegativeHopClass::Nonnegative;
}

[[nodiscard]] TheoremEdgeVisibility visibility_for_view(
    TheoremGraphViewKind kind) noexcept {
    switch (kind) {
        case TheoremGraphViewKind::RealObjective:
            return TheoremEdgeVisibility::Objective;
        case TheoremGraphViewKind::Search:
            return TheoremEdgeVisibility::Search;
        case TheoremGraphViewKind::Potential:
            return TheoremEdgeVisibility::Potential;
    }
    return TheoremEdgeVisibility::None;
}

[[nodiscard]] std::optional<std::string> visibility_error(
    TheoremEdgeRole role, TheoremEdgeVisibility visibility) {
    constexpr std::uint8_t known_bits =
        static_cast<std::uint8_t>(TheoremEdgeVisibility::Objective) |
        static_cast<std::uint8_t>(TheoremEdgeVisibility::Search) |
        static_cast<std::uint8_t>(TheoremEdgeVisibility::Potential);
    const std::uint8_t bits = static_cast<std::uint8_t>(visibility);
    if (bits == 0U) {
        return "an active edge must be visible in at least one theorem view";
    }
    if ((bits & static_cast<std::uint8_t>(~known_bits)) != 0U) {
        return "edge visibility contains an unknown bit";
    }

    const bool objective =
        has_visibility(visibility, TheoremEdgeVisibility::Objective);
    const bool search =
        has_visibility(visibility, TheoremEdgeVisibility::Search);
    const bool potential =
        has_visibility(visibility, TheoremEdgeVisibility::Potential);

    if (role == TheoremEdgeRole::Real && !objective) {
        return "a real edge must be visible in the real-objective view";
    }
    if (role == TheoremEdgeRole::Auxiliary && objective) {
        return "an auxiliary edge cannot be visible in the real-objective "
               "view";
    }
    if (objective && !search) {
        return "an objective edge must also be visible in hop searches";
    }
    if (search && !potential) {
        return "a search edge must also constrain feasible potentials";
    }
    return std::nullopt;
}

[[nodiscard]] bool weights_equal(long double left, long double right,
                                 long double magnitude_scale,
                                 double absolute_tolerance,
                                 double relative_tolerance) noexcept {
    const long double difference = std::fabs(left - right);
    const long double scale =
        std::max({1.0L, std::fabs(left), std::fabs(right), magnitude_scale});
    return difference <= static_cast<long double>(absolute_tolerance) +
                             static_cast<long double>(relative_tolerance) *
                                 scale;
}

enum class SequenceProblem : std::uint8_t {
    None,
    Reference,
    Endpoints,
    Weight,
    CanonicalSignature,
};

struct SequenceAnalysis {
    SequenceProblem problem = SequenceProblem::None;
    std::string message;
};

[[nodiscard]] SequenceAnalysis analyze_sequence(
    const TheoremEdgeRecord& owner,
    const std::vector<TheoremEdgeId>& sequence,
    const std::vector<TheoremEdgeRecord>& edges,
    const std::vector<double>* alternate_weights, double absolute_tolerance,
    double relative_tolerance) {
    if (sequence.empty()) {
        return {};
    }

    TheoremVertexId current = owner.from;
    long double weight = 0.0L;
    long double magnitude = 0.0L;
    CanonicalSignature signature = canonical_zero_signature();
    for (std::size_t index = 0; index < sequence.size(); ++index) {
        const TheoremEdgeId id = sequence[index];
        if (id >= edges.size()) {
            return {SequenceProblem::Reference,
                    "sequence references nonexistent edge " +
                        std::to_string(id)};
        }
        if (id == owner.id) {
            return {SequenceProblem::Reference,
                    "sequence directly references its owning edge"};
        }

        const TheoremEdgeRecord& edge = edges[id];
        if (edge.from != current) {
            return {SequenceProblem::Endpoints,
                    "sequence is not contiguous at position " +
                        std::to_string(index)};
        }
        current = edge.to;
        const long double edge_weight = static_cast<long double>(
            alternate_weights == nullptr ? edge.weight
                                         : (*alternate_weights)[id]);
        weight += edge_weight;
        magnitude += std::fabs(edge_weight);
        try {
            signature = canonical_signature_add(
                signature, edge.canonical_signature);
        } catch (const std::overflow_error&) {
            return {SequenceProblem::CanonicalSignature,
                    "sequence canonical signature overflowed"};
        }
    }

    if (current != owner.to) {
        return {SequenceProblem::Endpoints,
                "sequence has the wrong terminal endpoint"};
    }

    const double owner_weight =
        alternate_weights == nullptr ? owner.weight
                                     : (*alternate_weights)[owner.id];
    if (!std::isfinite(weight) ||
        !weights_equal(weight, static_cast<long double>(owner_weight),
                       magnitude,
                       absolute_tolerance, relative_tolerance)) {
        return {SequenceProblem::Weight,
                "sequence weight does not equal its owning edge weight"};
    }
    if (signature != owner.canonical_signature) {
        return {SequenceProblem::CanonicalSignature,
                "sequence canonical signature does not equal its owning "
                "edge signature"};
    }
    return {};
}

void throw_for_bad_sequence(const char* name,
                            const SequenceAnalysis& analysis) {
    if (analysis.problem != SequenceProblem::None) {
        throw std::invalid_argument(std::string(name) + ": " +
                                    analysis.message);
    }
}

void validate_all_provenance_weights(
    const std::vector<TheoremEdgeRecord>& edges,
    const std::vector<double>& candidate_weights) {
    for (const TheoremEdgeRecord& edge : edges) {
        if (!edge.witness.empty()) {
            throw_for_bad_sequence(
                "weight update would invalidate a witness",
                analyze_sequence(edge, edge.witness, edges,
                                 &candidate_weights,
                                 default_absolute_tolerance,
                                 default_relative_tolerance));
        }
        if (!edge.replacement.empty()) {
            throw_for_bad_sequence(
                "weight update would invalidate a replacement",
                analyze_sequence(edge, edge.replacement, edges,
                                 &candidate_weights,
                                 default_absolute_tolerance,
                                 default_relative_tolerance));
        }
    }
}

[[nodiscard]] bool replacement_dependency_reaches(
    TheoremEdgeId start, TheoremEdgeId target,
    const std::vector<TheoremEdgeRecord>& edges,
    std::vector<bool>& visiting) {
    if (start == target) {
        return true;
    }
    if (start >= edges.size() || edges[start].active || visiting[start]) {
        return false;
    }

    visiting[start] = true;
    for (const TheoremEdgeId child : edges[start].replacement) {
        if (replacement_dependency_reaches(child, target, edges, visiting)) {
            visiting[start] = false;
            return true;
        }
    }
    visiting[start] = false;
    return false;
}

[[nodiscard]] TheoremViolationCode sequence_violation_code(
    SequenceProblem problem, bool replacement) noexcept {
    switch (problem) {
        case SequenceProblem::Reference:
            return replacement ? TheoremViolationCode::ReplacementReference
                               : TheoremViolationCode::WitnessReference;
        case SequenceProblem::Endpoints:
            return replacement ? TheoremViolationCode::ReplacementEndpoints
                               : TheoremViolationCode::WitnessEndpoints;
        case SequenceProblem::Weight:
            return replacement ? TheoremViolationCode::ReplacementWeight
                               : TheoremViolationCode::WitnessWeight;
        case SequenceProblem::CanonicalSignature:
            return replacement
                       ? TheoremViolationCode::ReplacementCanonicalSignature
                       : TheoremViolationCode::WitnessCanonicalSignature;
        case SequenceProblem::None:
            break;
    }
    return replacement ? TheoremViolationCode::ReplacementReference
                       : TheoremViolationCode::WitnessReference;
}

}  // namespace

TheoremGraph::TheoremGraph(
    std::uint64_t canonical_seed,
    bool enable_runtime_proof_collision_shadow)
    : canonical_seed_(canonical_seed),
      runtime_proof_collision_shadow_enabled_(
          enable_runtime_proof_collision_shadow &&
          runtime_proof_checks_enabled) {}

void TheoremValidationReport::throw_if_invalid() const {
    if (ok()) {
        return;
    }

    std::ostringstream message;
    message << "theorem graph validation failed with " << issues.size()
            << " issue" << (issues.size() == 1 ? "" : "s") << ':';
    for (const TheoremValidationIssue& issue : issues) {
        message << "\n- " << issue.message;
    }
    throw std::logic_error(message.str());
}

TheoremGraph TheoremGraph::from_directed_graph(
    const DirectedGraph& graph, std::uint64_t canonical_seed,
    bool enable_runtime_proof_collision_shadow) {
    TheoremGraph result(
        canonical_seed, enable_runtime_proof_collision_shadow);
    result.reserve_vertices(graph.vertex_count());
    result.reserve_edges(graph.edge_count());
    for (Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
        static_cast<void>(result.add_original_vertex());
    }
    for (const Edge& edge : graph.edges()) {
        result.add_edge(edge.from, edge.to, edge.weight,
                        TheoremEdgeRole::Real);
    }
    return result;
}

void TheoremGraph::reserve_vertices(std::size_t count) {
    vertices_.reserve(count);
    outgoing_.reserve(count);
    incoming_.reserve(count);
}

void TheoremGraph::reserve_edges(std::size_t count) { edges_.reserve(count); }

TheoremVertexId TheoremGraph::add_vertex(std::size_t steiner_level) {
    const TheoremVertexId id = vertices_.size();
    vertices_.push_back(TheoremVertexRecord{id, steiner_level, id});
    outgoing_.emplace_back();
    incoming_.emplace_back();
    return id;
}

TheoremVertexId TheoremGraph::add_original_vertex() { return add_vertex(0); }

TheoremVertexId TheoremGraph::add_steiner_vertex(
    std::size_t steiner_level) {
    if (steiner_level == 0) {
        throw std::invalid_argument(
            "a Steiner vertex must have a positive Steiner level");
    }
    return add_vertex(steiner_level);
}

TheoremVertexId TheoremGraph::add_vertex_copy(TheoremVertexId source) {
    validate_vertex_id(source);
    const TheoremVertexRecord& source_record = vertices_[source];
    const TheoremVertexId id = vertices_.size();
    vertices_.push_back(TheoremVertexRecord{
        id, source_record.steiner_level, source_record.original_vertex});
    outgoing_.emplace_back();
    incoming_.emplace_back();
    return id;
}

std::size_t TheoremGraph::vertex_count() const noexcept {
    return vertices_.size();
}

std::size_t TheoremGraph::edge_count() const noexcept { return edges_.size(); }

const TheoremVertexRecord& TheoremGraph::vertex(TheoremVertexId id) const {
    validate_vertex_id(id);
    return vertices_[id];
}

const TheoremEdgeRecord& TheoremGraph::edge(TheoremEdgeId id) const {
    validate_edge_id(id);
    return edges_[id];
}

CanonicalSignature TheoremGraph::canonical_signature_of_path(
    const std::vector<TheoremEdgeId>& path) const {
    return sum_signatures(path, edges_);
}

std::uint64_t TheoremGraph::canonical_seed() const noexcept {
    return canonical_seed_;
}

bool TheoremGraph::runtime_proof_collision_shadow_enabled()
    const noexcept {
    return runtime_proof_collision_shadow_enabled_;
}

std::vector<TheoremVertexId> TheoremGraph::copies_of(
    TheoremVertexId canonical_vertex) const {
    validate_vertex_id(canonical_vertex);
    if (vertices_[canonical_vertex].original_vertex != canonical_vertex) {
        throw std::invalid_argument(
            "copies_of() requires a canonical vertex ID");
    }

    std::vector<TheoremVertexId> result;
    for (const TheoremVertexRecord& vertex : vertices_) {
        if (vertex.original_vertex == canonical_vertex) {
            result.push_back(vertex.id);
        }
    }
    return result;
}

std::vector<TheoremVertexId> TheoremGraph::vertices_at_steiner_level(
    std::size_t level) const {
    std::vector<TheoremVertexId> result;
    for (const TheoremVertexRecord& vertex : vertices_) {
        if (vertex.steiner_level == level) {
            result.push_back(vertex.id);
        }
    }
    return result;
}

TheoremEdgeId TheoremGraph::add_edge(TheoremVertexId from,
                                     TheoremVertexId to, double weight,
                                     TheoremEdgeRole role) {
    TheoremEdgeSpec spec;
    spec.from = from;
    spec.to = to;
    spec.weight = weight;
    spec.role = role;
    return add_edge(std::move(spec));
}

TheoremEdgeId TheoremGraph::add_edge(
    TheoremVertexId from, TheoremVertexId to, double weight,
    TheoremEdgeRole role, TheoremEdgeVisibility visibility) {
    TheoremEdgeSpec spec;
    spec.from = from;
    spec.to = to;
    spec.weight = weight;
    spec.role = role;
    spec.visibility = visibility;
    return add_edge(std::move(spec));
}

TheoremEdgeId TheoremGraph::add_edge(TheoremEdgeSpec spec) {
    validate_vertex_id(spec.from);
    validate_vertex_id(spec.to);
    if (!std::isfinite(spec.weight)) {
        throw std::invalid_argument("theorem edge weight must be finite");
    }

    const TheoremEdgeVisibility visibility =
        spec.visibility.value_or(default_visibility(spec.role));
    if (const auto problem = visibility_error(spec.role, visibility)) {
        throw std::invalid_argument(*problem);
    }

    const TheoremGeneration generation =
        spec.generation.value_or(current_generation_);
    const TheoremEdgeId id = edges_.size();
    TheoremEdgeRecord record;
    record.id = id;
    record.from = spec.from;
    record.to = spec.to;
    record.weight = spec.weight;
    record.role = spec.role;
    record.visibility = visibility;
    record.active = true;
    record.negative_hop =
        spec.negative_hop.value_or(class_from_weight(spec.weight));
    record.generation = generation;
    record.witness = std::move(spec.witness);
    if (spec.canonical_signature.has_value()) {
        record.canonical_signature = *spec.canonical_signature;
    } else if (!record.witness.empty()) {
        record.canonical_signature = sum_signatures(record.witness, edges_);
    } else {
        record.canonical_signature.objective_defect =
            CanonicalValue{0, spec.role == TheoremEdgeRole::Auxiliary ? 1U
                                                                      : 0U};
        record.canonical_signature.isolation_primary = canonical_atom(
            canonical_seed_, id, UINT64_C(0x243f6a8885a308d3),
            false);
        record.canonical_signature.isolation_secondary = canonical_atom(
            canonical_seed_, id, UINT64_C(0x13198a2e03707344),
            runtime_proof_collision_shadow_enabled_);
    }
    record.encoding_primary = canonical_atom(
        canonical_seed_, id, UINT64_C(0xa4093822299f31d0),
        false);
    record.encoding_secondary = canonical_atom(
        canonical_seed_, id, UINT64_C(0x082efa98ec4e6c89),
        runtime_proof_collision_shadow_enabled_);

    if (!record.witness.empty()) {
        throw_for_bad_sequence(
            "invalid edge witness",
            analyze_sequence(record, record.witness, edges_, nullptr,
                             default_absolute_tolerance,
                             default_relative_tolerance));
    }

    // These three mutations cannot throw after their reserves below.  Grow
    // geometrically: reserving exactly size()+1 on every insertion defeats
    // vector's amortization and turns a large shortcut batch quadratic.
    const auto grown_capacity = [](std::size_t required,
                                   std::size_t current,
                                   std::size_t maximum) {
        if (required > maximum) {
            throw std::length_error("theorem edge container is too large");
        }
        if (current >= required) {
            return current;
        }
        std::size_t result = std::max<std::size_t>(current, 1);
        while (result < required) {
            if (result > maximum / 2) {
                result = maximum;
            } else {
                result *= 2;
            }
        }
        return result;
    };
    edges_.reserve(grown_capacity(edges_.size() + 1, edges_.capacity(),
                                  edges_.max_size()));
    active_edges_.reserve(grown_capacity(
        active_edges_.size() + 1, active_edges_.capacity(),
        active_edges_.max_size()));
    active_edge_position_.reserve(grown_capacity(
        active_edge_position_.size() + 1,
        active_edge_position_.capacity(),
        active_edge_position_.max_size()));
    std::vector<TheoremEdgeId>& outgoing = outgoing_[record.from];
    outgoing.reserve(grown_capacity(outgoing.size() + 1,
                                    outgoing.capacity(),
                                    outgoing.max_size()));
    std::vector<TheoremEdgeId>& incoming = incoming_[record.to];
    incoming.reserve(grown_capacity(incoming.size() + 1,
                                    incoming.capacity(),
                                    incoming.max_size()));
    edges_.push_back(std::move(record));
    active_edge_position_.push_back(active_edges_.size());
    active_edges_.push_back(id);
    outgoing.push_back(id);
    incoming.push_back(id);
    current_generation_ = std::max(current_generation_, generation);
    return id;
}

void TheoremGraph::set_witness(TheoremEdgeId id,
                               std::vector<TheoremEdgeId> witness) {
    validate_edge_id(id);
    if (!witness.empty()) {
        throw_for_bad_sequence(
            "invalid edge witness",
            analyze_sequence(edges_[id], witness, edges_, nullptr,
                             default_absolute_tolerance,
                             default_relative_tolerance));
    }
    edges_[id].witness = std::move(witness);
}

void TheoremGraph::clear_witness(TheoremEdgeId id) {
    validate_edge_id(id);
    edges_[id].witness.clear();
}

void TheoremGraph::deactivate_edge(TheoremEdgeId id) {
    validate_edge_id(id);
    TheoremEdgeRecord& record = edges_[id];
    if (!record.active) {
        throw std::logic_error("edge is already inactive");
    }
    unregister_active_edge(id);
    record.active = false;
    record.replacement.clear();
}

void TheoremGraph::replace_edge(
    TheoremEdgeId id, std::vector<TheoremEdgeId> replacement) {
    std::vector<TheoremEdgeReplacementRequest> requests;
    requests.push_back(TheoremEdgeReplacementRequest{
        id, std::move(replacement)});
    replace_edges_batch(std::move(requests));
}

void TheoremGraph::replace_edges_batch(
    std::vector<TheoremEdgeReplacementRequest> requests) {
    if (requests.empty()) {
        return;
    }

    replacement_request_stamp_.resize(edges_.size(), 0U);
    replacement_request_index_.resize(edges_.size());
    replacement_state_stamp_.resize(edges_.size(), 0U);
    replacement_state_.resize(edges_.size());
    ++replacement_scratch_epoch_;
    if (replacement_scratch_epoch_ == 0U) {
        // Epoch wrap is practically unreachable, but clearing once here
        // preserves correctness without making ordinary calls scan history.
        std::fill(replacement_request_stamp_.begin(),
                  replacement_request_stamp_.end(), 0U);
        std::fill(replacement_state_stamp_.begin(),
                  replacement_state_stamp_.end(), 0U);
        replacement_scratch_epoch_ = 1U;
    }
    const std::uint64_t epoch = replacement_scratch_epoch_;

    // First validate every request locally and build the prospective owner
    // map.  Nothing below mutates graph state until the final commit loop.
    for (std::size_t index = 0; index < requests.size(); ++index) {
        const TheoremEdgeReplacementRequest& request = requests[index];
        validate_edge_id(request.edge);
        if (!edges_[request.edge].active) {
            throw std::logic_error(
                "replace_edges_batch() requires active edges");
        }
        if (replacement_request_stamp_[request.edge] == epoch) {
            throw std::invalid_argument(
                "an edge occurs more than once in a replacement batch");
        }
        if (request.replacement.empty()) {
            throw std::invalid_argument(
                "a replacement path cannot be empty");
        }
        replacement_request_stamp_[request.edge] = epoch;
        replacement_request_index_[request.edge] = index;
    }
    for (const TheoremEdgeReplacementRequest& request : requests) {
        throw_for_bad_sequence(
            "invalid edge replacement",
            analyze_sequence(edges_[request.edge], request.replacement,
                             edges_, nullptr, default_absolute_tolerance,
                             default_relative_tolerance));
    }

    // Color the prospective replacement DAG once.  A target of this batch
    // is treated as inactive even though the transaction has not committed,
    // so interdependent requests are checked against their final state.  An
    // iterative traversal avoids consuming the call stack on a long chain.
    struct Frame {
        TheoremEdgeId edge = 0;
        std::size_t next_child = 0;
    };
    std::vector<Frame> stack;
    stack.reserve(requests.size());

    auto state_of = [&](TheoremEdgeId id) noexcept -> std::uint8_t {
        return replacement_state_stamp_[id] == epoch
                   ? replacement_state_[id]
                   : 0U;
    };
    auto set_state = [&](TheoremEdgeId id, std::uint8_t state) noexcept {
        replacement_state_stamp_[id] = epoch;
        replacement_state_[id] = state;
    };

    auto prospective_replacement =
        [&](TheoremEdgeId id) -> const std::vector<TheoremEdgeId>* {
        if (replacement_request_stamp_[id] == epoch) {
            return &requests[replacement_request_index_[id]].replacement;
        }
        if (edges_[id].active) {
            return nullptr;
        }
        if (edges_[id].replacement.empty()) {
            throw std::logic_error(
                "inactive edge has no replacement path");
        }
        return &edges_[id].replacement;
    };

    for (const TheoremEdgeReplacementRequest& request : requests) {
        if (state_of(request.edge) == 2U) {
            continue;
        }
        set_state(request.edge, 1U);
        stack.push_back(Frame{request.edge, 0});
        while (!stack.empty()) {
            Frame& frame = stack.back();
            const std::vector<TheoremEdgeId>* dependencies =
                prospective_replacement(frame.edge);
            if (dependencies == nullptr ||
                frame.next_child == dependencies->size()) {
                set_state(frame.edge, 2U);
                stack.pop_back();
                continue;
            }

            const TheoremEdgeId child =
                (*dependencies)[frame.next_child++];
            if (child >= edges_.size()) {
                // New requests were already checked by analyze_sequence();
                // retain a defensive check for historical state.
                throw std::logic_error(
                    "replacement references a nonexistent edge");
            }
            if (state_of(child) == 1U) {
                throw std::invalid_argument(
                    "replacement batch would create a dependency cycle");
            }
            if (state_of(child) == 2U) {
                continue;
            }

            const std::vector<TheoremEdgeId>* child_dependencies =
                prospective_replacement(child);
            if (child_dependencies != nullptr &&
                replacement_request_stamp_[child] != epoch) {
                // Existing replacement records are normally already valid,
                // but checking each reached record once makes the transaction
                // robust against malformed imported/history state.
                throw_for_bad_sequence(
                    "malformed replacement",
                    analyze_sequence(edges_[child], *child_dependencies,
                                     edges_, nullptr,
                                     default_absolute_tolerance,
                                     default_relative_tolerance));
            }
            set_state(child, 1U);
            stack.push_back(Frame{child, 0});
        }
    }

    // std::vector::swap with the standard allocator is noexcept.  All
    // allocation and validation happened above, so this loop is the atomic
    // commit point for the active/replacement state.
    for (TheoremEdgeReplacementRequest& request : requests) {
        TheoremEdgeRecord& edge = edges_[request.edge];
        unregister_active_edge(request.edge);
        edge.replacement.swap(request.replacement);
        edge.active = false;
    }
}

void TheoremGraph::set_replacement(
    TheoremEdgeId id, std::vector<TheoremEdgeId> replacement) {
    validate_edge_id(id);
    if (edges_[id].active) {
        throw std::logic_error(
            "set_replacement() requires an inactive edge");
    }
    if (replacement.empty()) {
        throw std::invalid_argument("a replacement path cannot be empty");
    }

    throw_for_bad_sequence(
        "invalid edge replacement",
        analyze_sequence(edges_[id], replacement, edges_, nullptr,
                         default_absolute_tolerance,
                         default_relative_tolerance));

    std::vector<bool> visiting(edges_.size(), false);
    for (const TheoremEdgeId child : replacement) {
        if (replacement_dependency_reaches(child, id, edges_, visiting)) {
            throw std::invalid_argument(
                "replacement would create a dependency cycle");
        }
        static_cast<void>(resolve_to_active_edges(child));
    }
    edges_[id].replacement = std::move(replacement);
}

void TheoremGraph::clear_replacement(TheoremEdgeId id) {
    validate_edge_id(id);
    if (edges_[id].active) {
        throw std::logic_error(
            "clear_replacement() requires an inactive edge");
    }
    edges_[id].replacement.clear();
}

void TheoremGraph::reactivate_edge(TheoremEdgeId id) {
    validate_edge_id(id);
    if (edges_[id].active) {
        throw std::logic_error("edge is already active");
    }
    active_edges_.reserve(active_edges_.size() + 1);
    register_active_edge(id);
    edges_[id].active = true;
    edges_[id].replacement.clear();
}

std::vector<TheoremEdgeId> TheoremGraph::resolve_to_active_edges(
    TheoremEdgeId root) const {
    validate_edge_id(root);

    // Flatten one requested path directly.  Memoizing the flattened vector at
    // every internal prefix is attractive for a general DAG, but the compact
    // shortcut certificates are persistent prefix/suffix chains: doing so
    // stores 1+2+...+L edge IDs for a single length-L path.  This iterative
    // traversal retains only the output and an O(depth) stack, while revisits
    // are charged to the active leaves they emit.
    struct Frame {
        TheoremEdgeId edge = 0;
        std::size_t next_child = 0;
    };
    std::vector<Frame> stack;
    std::unordered_set<TheoremEdgeId> on_stack;
    std::vector<TheoremEdgeId> result;

    auto enter = [&](TheoremEdgeId id) {
        if (id >= edges_.size()) {
            throw std::logic_error(
                "replacement references a nonexistent edge");
        }
        const TheoremEdgeRecord& record = edges_[id];
        if (record.active) {
            result.push_back(id);
            return;
        }
        if (on_stack.count(id) != 0U) {
            throw std::logic_error("replacement dependency cycle detected");
        }
        if (record.replacement.empty()) {
            throw std::logic_error(
                "inactive edge has no replacement path");
        }
        throw_for_bad_sequence(
            "malformed replacement",
            analyze_sequence(record, record.replacement, edges_, nullptr,
                             default_absolute_tolerance,
                             default_relative_tolerance));
        on_stack.insert(id);
        stack.push_back(Frame{id, 0});
    };

    enter(root);
    while (!stack.empty()) {
        Frame& frame = stack.back();
        const std::vector<TheoremEdgeId>& replacement =
            edges_[frame.edge].replacement;
        if (frame.next_child == replacement.size()) {
            on_stack.erase(frame.edge);
            stack.pop_back();
            continue;
        }
        enter(replacement[frame.next_child++]);
    }
    if (!edges_[root].active) {
        throw_for_bad_sequence(
            "resolved replacement is malformed",
            analyze_sequence(edges_[root], result, edges_, nullptr,
                             default_absolute_tolerance,
                             default_relative_tolerance));
    }
    return result;
}

void TheoremGraph::update_edge_weight(
    TheoremEdgeId id, double weight,
    TheoremWeightClassificationPolicy classification_policy) {
    update_edge_weights({TheoremEdgeWeightUpdate{id, weight}},
                        classification_policy);
}

void TheoremGraph::update_edge_weights(
    const std::vector<TheoremEdgeWeightUpdate>& updates,
    TheoremWeightClassificationPolicy classification_policy) {
    if (updates.empty()) {
        return;
    }

    std::vector<double> candidate_weights;
    candidate_weights.reserve(edges_.size());
    for (const TheoremEdgeRecord& edge : edges_) {
        candidate_weights.push_back(edge.weight);
    }
    std::vector<bool> seen(edges_.size(), false);

    for (const TheoremEdgeWeightUpdate& update : updates) {
        validate_edge_id(update.edge);
        if (!std::isfinite(update.weight)) {
            throw std::invalid_argument("theorem edge weight must be finite");
        }
        if (seen[update.edge]) {
            throw std::invalid_argument(
                "an edge occurs more than once in a weight-update batch");
        }
        seen[update.edge] = true;
        candidate_weights[update.edge] = update.weight;
    }

    validate_all_provenance_weights(edges_, candidate_weights);

    for (const TheoremEdgeWeightUpdate& update : updates) {
        TheoremEdgeRecord& record = edges_[update.edge];
        record.weight = update.weight;
        if (classification_policy ==
            TheoremWeightClassificationPolicy::
                ReclassifyUpdatedEdgesFromSign) {
            record.negative_hop = class_from_weight(update.weight);
        }
    }
}

void TheoremGraph::set_edge_visibility(
    TheoremEdgeId id, TheoremEdgeVisibility visibility) {
    validate_edge_id(id);
    if (const auto problem = visibility_error(edges_[id].role, visibility)) {
        throw std::invalid_argument(*problem);
    }
    edges_[id].visibility = visibility;
}

TheoremGeneration TheoremGraph::current_generation() const noexcept {
    return current_generation_;
}

TheoremGeneration TheoremGraph::advance_generation() {
    if (current_generation_ ==
        std::numeric_limits<TheoremGeneration>::max()) {
        throw std::overflow_error("theorem graph generation overflow");
    }
    ++current_generation_;
    return current_generation_;
}

void TheoremGraph::advance_to_generation(TheoremGeneration generation) {
    if (generation < current_generation_) {
        throw std::invalid_argument(
            "theorem graph generations cannot move backwards");
    }
    current_generation_ = generation;
}

void TheoremGraph::freeze_negative_hops() {
    if (negative_hops_frozen_) {
        return;
    }
    reclassify_active_negative_hops_from_current_signs();
    negative_hops_frozen_ = true;
}

void TheoremGraph::unfreeze_negative_hops() {
    negative_hops_frozen_ = false;
}

void TheoremGraph::reclassify_active_negative_hops_from_current_signs() {
    for (TheoremEdgeRecord& edge : edges_) {
        if (edge.active) {
            edge.negative_hop = class_from_weight(edge.weight);
        }
    }
}

void TheoremGraph::reclassify_negative_hops_from_current_signs() {
    for (TheoremEdgeRecord& edge : edges_) {
        edge.negative_hop = class_from_weight(edge.weight);
    }
}

void TheoremGraph::reclassify_edge(TheoremEdgeId id,
                                   NegativeHopClass classification) {
    validate_edge_id(id);
    edges_[id].negative_hop = classification;
}

bool TheoremGraph::negative_hops_frozen() const noexcept {
    return negative_hops_frozen_;
}

void TheoremGraph::reweight(const std::vector<double>& potential) {
    if (potential.size() != vertices_.size()) {
        throw std::invalid_argument(
            "a reweighting potential must contain one value per vertex");
    }
    for (const double value : potential) {
        if (!std::isfinite(value)) {
            throw std::invalid_argument(
                "reweighting potential values must be finite");
        }
    }

    const long double double_limit =
        static_cast<long double>(std::numeric_limits<double>::max());
    std::vector<double> candidate_weights;
    candidate_weights.reserve(edges_.size());
    for (const TheoremEdgeRecord& edge : edges_) {
        const long double candidate =
            static_cast<long double>(edge.weight) +
            static_cast<long double>(potential[edge.from]) -
            static_cast<long double>(potential[edge.to]);
        if (!std::isfinite(candidate) || candidate > double_limit ||
            candidate < -double_limit) {
            throw std::overflow_error(
                "reweighted theorem edge is outside the finite double "
                "range");
        }
        candidate_weights.push_back(static_cast<double>(candidate));
    }

    validate_all_provenance_weights(edges_, candidate_weights);

    for (TheoremEdgeId id = 0; id < edges_.size(); ++id) {
        edges_[id].weight = candidate_weights[id];
        if (!negative_hops_frozen_ && edges_[id].active) {
            edges_[id].negative_hop =
                class_from_weight(candidate_weights[id]);
        }
    }
}

const std::vector<TheoremEdgeId>& TheoremGraph::all_outgoing_edges(
    TheoremVertexId id) const {
    validate_vertex_id(id);
    return outgoing_[id];
}

const std::vector<TheoremEdgeId>& TheoremGraph::all_incoming_edges(
    TheoremVertexId id) const {
    validate_vertex_id(id);
    return incoming_[id];
}

std::vector<TheoremEdgeId> TheoremGraph::active_edge_ids(
    TheoremGraphViewKind kind) const {
    std::vector<TheoremEdgeId> result;
    result.reserve(active_edges_.size());
    for (const TheoremEdgeId id : active_edges_) {
        const TheoremEdgeRecord& edge = edges_[id];
        if (edge_is_visible(edge, kind)) {
            result.push_back(edge.id);
        }
    }
    std::sort(result.begin(), result.end());
    return result;
}

std::vector<TheoremEdgeId> TheoremGraph::active_record_ids() const {
    std::vector<TheoremEdgeId> result = active_edges_;
    std::sort(result.begin(), result.end());
    return result;
}

std::vector<TheoremEdgeId> TheoremGraph::active_outgoing_edges(
    TheoremVertexId id, TheoremGraphViewKind kind) const {
    validate_vertex_id(id);
    std::vector<TheoremEdgeId> result;
    for (const TheoremEdgeId edge_id : outgoing_[id]) {
        if (edge_is_visible(edges_[edge_id], kind)) {
            result.push_back(edge_id);
        }
    }
    return result;
}

std::vector<TheoremEdgeId> TheoremGraph::active_incoming_edges(
    TheoremVertexId id, TheoremGraphViewKind kind) const {
    validate_vertex_id(id);
    std::vector<TheoremEdgeId> result;
    for (const TheoremEdgeId edge_id : incoming_[id]) {
        if (edge_is_visible(edges_[edge_id], kind)) {
            result.push_back(edge_id);
        }
    }
    return result;
}

TheoremGraphView TheoremGraph::view(TheoremGraphViewKind kind) const {
    return TheoremGraphView(*this, kind);
}

TheoremGraphView TheoremGraph::real_objective_view() const {
    return view(TheoremGraphViewKind::RealObjective);
}

TheoremGraphView TheoremGraph::search_view() const {
    return view(TheoremGraphViewKind::Search);
}

TheoremGraphView TheoremGraph::potential_view() const {
    return view(TheoremGraphViewKind::Potential);
}

TheoremValidationReport TheoremGraph::validate(
    const TheoremValidationOptions& options) const {
    if (!std::isfinite(options.absolute_weight_tolerance) ||
        !std::isfinite(options.relative_weight_tolerance) ||
        options.absolute_weight_tolerance < 0.0 ||
        options.relative_weight_tolerance < 0.0) {
        throw std::invalid_argument(
            "validation tolerances must be finite and nonnegative");
    }

    TheoremValidationReport report;
    auto add_vertex_issue = [&](TheoremViolationCode code,
                                TheoremVertexId vertex,
                                std::string message) {
        report.issues.push_back(TheoremValidationIssue{
            code, vertex, std::nullopt, std::move(message)});
    };
    auto add_edge_issue = [&](TheoremViolationCode code, TheoremEdgeId edge,
                              std::string message) {
        report.issues.push_back(TheoremValidationIssue{
            code, std::nullopt, edge, std::move(message)});
    };

    // validate() is explicitly a whole-history/debug operation, so checking
    // the live index against every stable record does not affect the normal
    // work profile.
    std::vector<bool> indexed_active(edges_.size(), false);
    if (active_edge_position_.size() != edges_.size()) {
        report.issues.push_back(TheoremValidationIssue{
            TheoremViolationCode::ActiveIndex, std::nullopt, std::nullopt,
            "active-edge position index has the wrong size"});
    } else {
        for (std::size_t position = 0; position < active_edges_.size();
             ++position) {
            const TheoremEdgeId id = active_edges_[position];
            if (id >= edges_.size()) {
                report.issues.push_back(TheoremValidationIssue{
                    TheoremViolationCode::ActiveIndex, std::nullopt,
                    std::nullopt,
                    "active-edge index references a nonexistent edge"});
                continue;
            }
            if (indexed_active[id] || !edges_[id].active ||
                active_edge_position_[id] != position) {
                add_edge_issue(
                    TheoremViolationCode::ActiveIndex, id,
                    "active-edge index contains a duplicate, tombstone, or "
                    "wrong reverse position");
            }
            indexed_active[id] = true;
        }
        for (const TheoremEdgeRecord& edge : edges_) {
            const bool has_position =
                active_edge_position_[edge.id] !=
                std::numeric_limits<std::size_t>::max();
            if (edge.active != indexed_active[edge.id] ||
                edge.active != has_position) {
                add_edge_issue(
                    TheoremViolationCode::ActiveIndex, edge.id,
                    "edge active flag disagrees with the live-record index");
            }
        }
    }

    if (options.check_original_mapping) {
        for (const TheoremVertexRecord& vertex : vertices_) {
            if (vertex.id >= vertices_.size() ||
                vertex.original_vertex >= vertices_.size()) {
                add_vertex_issue(
                    TheoremViolationCode::OriginalMapping, vertex.id,
                    "vertex " + std::to_string(vertex.id) +
                        " has an out-of-range canonical mapping");
                continue;
            }
            const TheoremVertexRecord& canonical =
                vertices_[vertex.original_vertex];
            if (canonical.original_vertex != canonical.id) {
                add_vertex_issue(
                    TheoremViolationCode::OriginalMapping, vertex.id,
                    "vertex " + std::to_string(vertex.id) +
                        " does not map directly to a canonical vertex");
            }
            if (canonical.steiner_level != vertex.steiner_level) {
                add_vertex_issue(
                    TheoremViolationCode::OriginalMapping, vertex.id,
                    "vertex copy " + std::to_string(vertex.id) +
                        " changed its canonical Steiner level");
            }
        }
    }

    if (options.check_role_visibility) {
        for (const TheoremEdgeRecord& edge : edges_) {
            if (const auto problem =
                    visibility_error(edge.role, edge.visibility)) {
                add_edge_issue(TheoremViolationCode::RoleVisibility, edge.id,
                               "edge " + std::to_string(edge.id) + ": " +
                                   *problem);
            }
        }
    }

    if (options.check_i1) {
        std::vector<std::vector<TheoremEdgeId>> negative_incidence(
            vertices_.size());
        for (const TheoremEdgeRecord& edge : edges_) {
            if (!edge_is_visible(edge, TheoremGraphViewKind::Search) ||
                !edge.is_negative_hop()) {
                continue;
            }
            negative_incidence[edge.from].push_back(edge.id);
            if (edge.to != edge.from) {
                negative_incidence[edge.to].push_back(edge.id);
            }

            if (edge.role == TheoremEdgeRole::Real) {
                const std::vector<TheoremEdgeId> outgoing =
                    active_outgoing_edges(edge.from,
                                          TheoremGraphViewKind::Search);
                if (outgoing.size() != 1 || outgoing.front() != edge.id) {
                    add_edge_issue(
                        TheoremViolationCode::I1RealNegativeTailOutgoing,
                        edge.id,
                        "I1: real negative-hop edge " +
                            std::to_string(edge.id) +
                            " is not the only search out-edge of its tail");
                }
                const std::vector<TheoremEdgeId> incoming =
                    active_incoming_edges(edge.to,
                                          TheoremGraphViewKind::Search);
                if (incoming.size() != 1 || incoming.front() != edge.id) {
                    add_edge_issue(
                        TheoremViolationCode::I1RealNegativeHeadIncoming,
                        edge.id,
                        "I1: real negative-hop edge " +
                            std::to_string(edge.id) +
                            " is not the only search in-edge of its head");
                }
            }
        }
        for (TheoremVertexId vertex = 0; vertex < vertices_.size(); ++vertex) {
            if (negative_incidence[vertex].size() > 1) {
                add_vertex_issue(
                    TheoremViolationCode::I1NegativeIncidence, vertex,
                    "I1: vertex " + std::to_string(vertex) +
                        " is incident to more than one negative-hop edge");
            }
        }
    }

    if (options.check_i2) {
        for (const TheoremEdgeRecord& edge : edges_) {
            if (!edge_is_visible(edge, TheoremGraphViewKind::Search)) {
                continue;
            }
            const std::size_t from_level =
                vertices_[edge.from].steiner_level;
            const std::size_t to_level = vertices_[edge.to].steiner_level;
            if (from_level != 0 && from_level == to_level) {
                add_edge_issue(
                    TheoremViolationCode::I2SameLevelSteinerEdge, edge.id,
                    "I2: edge " + std::to_string(edge.id) +
                        " joins Steiner vertices in the same level");
            }
        }
    }

    if (options.check_i4) {
        for (const TheoremEdgeRecord& edge : edges_) {
            if (!edge_is_visible(edge, TheoremGraphViewKind::Search) ||
                !edge.is_negative_hop()) {
                continue;
            }
            if (vertices_[edge.from].steiner_level != 0 ||
                vertices_[edge.to].steiner_level != 0) {
                add_edge_issue(
                    TheoremViolationCode::I4NegativeEdgeAtSteinerLevel,
                    edge.id,
                    "I4: negative-hop edge " + std::to_string(edge.id) +
                        " has a positive-level Steiner endpoint");
            }
        }
    }

    if (options.check_witnesses) {
        for (const TheoremEdgeRecord& edge : edges_) {
            if (edge.witness.empty()) {
                continue;
            }
            const SequenceAnalysis analysis = analyze_sequence(
                edge, edge.witness, edges_, nullptr,
                options.absolute_weight_tolerance,
                options.relative_weight_tolerance);
            if (analysis.problem != SequenceProblem::None) {
                add_edge_issue(
                    sequence_violation_code(analysis.problem, false), edge.id,
                    "witness for edge " + std::to_string(edge.id) + ": " +
                        analysis.message);
            }
        }
    }

    if (options.check_replacements) {
        for (const TheoremEdgeRecord& edge : edges_) {
            if (edge.active && !edge.replacement.empty()) {
                add_edge_issue(
                    TheoremViolationCode::ReplacementState, edge.id,
                    "active edge " + std::to_string(edge.id) +
                        " unexpectedly has a replacement path");
            }
            if (!edge.active && edge.replacement.empty() &&
                options.require_replacement_for_inactive_edges) {
                add_edge_issue(
                    TheoremViolationCode::ReplacementUnresolved, edge.id,
                    "inactive edge " + std::to_string(edge.id) +
                        " has no replacement path");
            }
            if (edge.replacement.empty()) {
                continue;
            }

            const SequenceAnalysis analysis = analyze_sequence(
                edge, edge.replacement, edges_, nullptr,
                options.absolute_weight_tolerance,
                options.relative_weight_tolerance);
            if (analysis.problem != SequenceProblem::None) {
                add_edge_issue(
                    sequence_violation_code(analysis.problem, true), edge.id,
                    "replacement for edge " + std::to_string(edge.id) +
                        ": " + analysis.message);
                continue;
            }

            if (options.require_replacements_to_resolve_to_active_edges) {
                try {
                    static_cast<void>(resolve_to_active_edges(edge.id));
                } catch (const std::logic_error& error) {
                    const std::string detail = error.what();
                    const bool cycle =
                        detail.find("cycle") != std::string::npos;
                    add_edge_issue(
                        cycle ? TheoremViolationCode::ReplacementCycle
                              : TheoremViolationCode::ReplacementUnresolved,
                        edge.id,
                        "replacement for edge " + std::to_string(edge.id) +
                            " cannot resolve: " + detail);
                }
            }
        }
    }

    if (options.require_frozen_class_to_match_current_sign) {
        for (const TheoremEdgeRecord& edge : edges_) {
            if (edge.negative_hop != class_from_weight(edge.weight)) {
                add_edge_issue(
                    TheoremViolationCode::FrozenSignMismatch, edge.id,
                    "edge " + std::to_string(edge.id) +
                        " has a frozen hop class different from its current "
                        "sign");
            }
        }
    }

    return report;
}

bool TheoremGraph::edge_is_visible(const TheoremEdgeRecord& edge,
                                   TheoremGraphViewKind kind) const {
    return edge.active &&
           has_visibility(edge.visibility, visibility_for_view(kind));
}

void TheoremGraph::register_active_edge(TheoremEdgeId id) {
    if (id >= active_edge_position_.size() ||
        active_edge_position_[id] !=
            std::numeric_limits<std::size_t>::max()) {
        throw std::logic_error("active-edge index is inconsistent");
    }
    active_edge_position_[id] = active_edges_.size();
    active_edges_.push_back(id);
}

void TheoremGraph::unregister_active_edge(TheoremEdgeId id) noexcept {
    const std::size_t position = active_edge_position_[id];
    const TheoremEdgeId moved = active_edges_.back();
    active_edges_[position] = moved;
    active_edge_position_[moved] = position;
    active_edges_.pop_back();
    active_edge_position_[id] =
        std::numeric_limits<std::size_t>::max();
}

void TheoremGraph::validate_vertex_id(TheoremVertexId id) const {
    if (id >= vertices_.size()) {
        throw std::out_of_range("theorem vertex ID is outside the graph");
    }
}

void TheoremGraph::validate_edge_id(TheoremEdgeId id) const {
    if (id >= edges_.size()) {
        throw std::out_of_range("theorem edge ID is outside the graph");
    }
}

TheoremGraphViewKind TheoremGraphView::kind() const noexcept { return kind_; }

std::size_t TheoremGraphView::vertex_count() const noexcept {
    return graph_->vertex_count();
}

std::size_t TheoremGraphView::edge_count() const {
    return graph_->active_edge_ids(kind_).size();
}

bool TheoremGraphView::contains_edge(TheoremEdgeId id) const {
    if (id >= graph_->edge_count()) {
        return false;
    }
    return graph_->edge_is_visible(graph_->edges_[id], kind_);
}

const TheoremVertexRecord& TheoremGraphView::vertex(
    TheoremVertexId id) const {
    return graph_->vertex(id);
}

const TheoremEdgeRecord& TheoremGraphView::edge(TheoremEdgeId id) const {
    if (!contains_edge(id)) {
        throw std::out_of_range("edge is not present in this theorem view");
    }
    return graph_->edge(id);
}

std::vector<TheoremEdgeId> TheoremGraphView::edge_ids() const {
    return graph_->active_edge_ids(kind_);
}

std::vector<TheoremEdgeId> TheoremGraphView::outgoing_edges(
    TheoremVertexId vertex) const {
    return graph_->active_outgoing_edges(vertex, kind_);
}

std::vector<TheoremEdgeId> TheoremGraphView::incoming_edges(
    TheoremVertexId vertex) const {
    return graph_->active_incoming_edges(vertex, kind_);
}

DirectedGraph TheoremGraphView::materialize() const {
    DirectedGraph result(vertex_count());
    const std::vector<TheoremEdgeId> ids = edge_ids();
    result.reserve_edges(ids.size());
    for (const TheoremEdgeId id : ids) {
        const TheoremEdgeRecord& record = graph_->edges_[id];
        result.add_edge(record.from, record.to, record.weight);
    }
    return result;
}

}  // namespace albf
