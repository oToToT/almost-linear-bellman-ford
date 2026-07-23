#include "albf/theorem_shortcuts.hpp"

#include "albf/config.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <limits>
#include <map>
#include <optional>
#include <queue>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>

namespace albf {
namespace {

constexpr double infinity = std::numeric_limits<double>::infinity();

[[nodiscard]] bool edge_is_objective(const TheoremEdgeRecord& edge) {
    return edge.active &&
           has_visibility(edge.visibility,
                          TheoremEdgeVisibility::Objective);
}

[[nodiscard]] double checked_weight(long double value,
                                    const char* message) {
    const long double limit =
        static_cast<long double>(std::numeric_limits<double>::max());
    if (!std::isfinite(value) || value > limit || value < -limit) {
        throw std::overflow_error(message);
    }
    const double result = static_cast<double>(value);
    return result == 0.0 ? 0.0 : result;
}

struct SearchSnapshot {
    std::vector<TheoremEdgeId> edges;
    std::vector<TheoremEdgeId> frozen_edges;
    std::vector<std::vector<TheoremEdgeId>> outgoing;
    std::vector<std::vector<TheoremEdgeId>> incoming;
    std::vector<std::optional<TheoremEdgeId>> frozen_outgoing;
    std::vector<std::optional<TheoremEdgeId>> frozen_incoming;
};

[[nodiscard]] SearchSnapshot snapshot_search_graph(
    const TheoremGraph& graph) {
    SearchSnapshot snapshot;
    snapshot.edges =
        graph.active_edge_ids(TheoremGraphViewKind::Search);
    snapshot.outgoing.resize(graph.vertex_count());
    snapshot.incoming.resize(graph.vertex_count());
    snapshot.frozen_outgoing.resize(graph.vertex_count());
    snapshot.frozen_incoming.resize(graph.vertex_count());

    for (const TheoremEdgeId id : snapshot.edges) {
        const TheoremEdgeRecord& edge = graph.edge(id);
        snapshot.outgoing[edge.from].push_back(id);
        snapshot.incoming[edge.to].push_back(id);
        if (edge.is_negative_hop()) {
            snapshot.frozen_edges.push_back(id);
            if (snapshot.frozen_outgoing[edge.from].has_value() ||
                snapshot.frozen_incoming[edge.to].has_value()) {
                // I1 validation below gives a more complete diagnostic, but
                // keep the snapshot safe even if validation is disabled in a
                // future caller.
                throw std::invalid_argument(
                    "frozen Search edges do not have unique incidence");
            }
            snapshot.frozen_outgoing[edge.from] = id;
            snapshot.frozen_incoming[edge.to] = id;
        } else if (edge.weight < 0.0) {
            throw std::invalid_argument(
                "an active non-frozen Search edge is currently negative");
        }
    }
    return snapshot;
}

struct CompactLabel {
    double distance = infinity;
    bool all_objective = false;
    std::size_t hop_count = std::numeric_limits<std::size_t>::max();
    CanonicalSignature canonical_signature;
    CanonicalValue encoding_primary;
    CanonicalValue encoding_secondary;
    std::optional<TheoremEdgeId> parent_edge;
    bool finalized = false;

    [[nodiscard]] bool reachable() const noexcept {
        return std::isfinite(distance);
    }
};

[[nodiscard]] bool canonical_rank_less(const CompactLabel& left,
                                       const CompactLabel& right) {
    if (left.canonical_signature != right.canonical_signature) {
        return left.canonical_signature < right.canonical_signature;
    }
    if (left.hop_count != right.hop_count) {
        return left.hop_count < right.hop_count;
    }
    if (left.encoding_primary != right.encoding_primary) {
        return left.encoding_primary < right.encoding_primary;
    }
    return left.encoding_secondary < right.encoding_secondary;
}

[[nodiscard]] bool same_canonical_rank(const CompactLabel& left,
                                       const CompactLabel& right) {
    return left.canonical_signature == right.canonical_signature &&
           left.hop_count == right.hop_count &&
           left.encoding_primary == right.encoding_primary &&
           left.encoding_secondary == right.encoding_secondary;
}

[[nodiscard]] bool canonical_rank_and_parent_less(
    const CompactLabel& left, const CompactLabel& right) {
    if (!same_canonical_rank(left, right)) {
        return canonical_rank_less(left, right);
    }
    return left.parent_edge < right.parent_edge;
}

// Every component before parent_edge is additive under path extension.  In
// particular objective_defect replaces the non-isotone all_objective
// preference, and the two isolation sums replace the suffix-local edge-ID
// tie.  The stable parent ID is reached only when the complete additive keys
// agree (whether from a seeded isolation collision or equivalent encodings).
[[nodiscard]] bool better_label(const CompactLabel& candidate,
                                const CompactLabel& current) {
    if (candidate.distance != current.distance) {
        return candidate.distance < current.distance;
    }
    return canonical_rank_and_parent_less(candidate, current);
}

[[nodiscard]] bool same_queue_key(const CompactLabel& left,
                                  const CompactLabel& right) {
    return left.distance == right.distance &&
           same_canonical_rank(left, right);
}

struct QueueEntry {
    TheoremVertexId vertex = 0;
    CompactLabel label;
};

struct WorseQueueEntry {
    [[nodiscard]] bool operator()(const QueueEntry& left,
                                  const QueueEntry& right) const {
        if (left.label.distance != right.label.distance) {
            return left.label.distance > right.label.distance;
        }
        if (!same_canonical_rank(left.label, right.label)) {
            return canonical_rank_less(right.label, left.label);
        }
        return left.vertex > right.vertex;
    }
};

[[nodiscard]] CompactLabel extend_label(
    const TheoremGraph& graph, const CompactLabel& base,
    TheoremEdgeId edge) {
    if (!base.reachable()) {
        return {};
    }
    const TheoremEdgeRecord& record = graph.edge(edge);
    if (base.hop_count == std::numeric_limits<std::size_t>::max()) {
        throw std::logic_error("a reachable compact label has no hop count");
    }
    CompactLabel result;
    result.distance = checked_weight(
        static_cast<long double>(base.distance) +
            static_cast<long double>(record.weight),
        "a canonical shortcut-search distance overflowed");
    result.all_objective =
        base.all_objective && edge_is_objective(record);
    if (base.hop_count == std::numeric_limits<std::size_t>::max() - 1) {
        throw std::overflow_error(
            "a compact shortcut-search path has too many edges");
    }
    result.hop_count = base.hop_count + 1;
    result.canonical_signature = canonical_signature_add(
        base.canonical_signature, record.canonical_signature);
    result.encoding_primary = canonical_value_add(
        base.encoding_primary, record.encoding_primary);
    result.encoding_secondary = canonical_value_add(
        base.encoding_secondary, record.encoding_secondary);
    result.parent_edge = edge;
    return result;
}

struct BoundedSearchCounters {
    std::size_t queue_pops = 0;
    std::size_t edge_scans = 0;
};

class BoundedSearchWorkspace {
public:
    explicit BoundedSearchWorkspace(std::size_t vertex_count)
        : labels_(vertex_count), path_macro_(vertex_count) {}

    void run(const TheoremGraph& graph, const SearchSnapshot& snapshot,
             TheoremVertexId root, bool reverse, double root_distance,
             bool root_all_objective, std::size_t root_hop_count,
             std::optional<TheoremEdgeId> root_parent_edge,
             double strict_threshold, BoundedSearchCounters& counters) {
        reset();
        reverse_ = reverse;
        touch(root);
        CompactLabel root_label;
        root_label.distance = root_distance;
        root_label.all_objective = root_all_objective;
        root_label.hop_count = root_hop_count;
        root_label.parent_edge = root_parent_edge;
        if (root_parent_edge.has_value()) {
            const TheoremEdgeRecord& edge = graph.edge(*root_parent_edge);
            root_label.canonical_signature = edge.canonical_signature;
            root_label.encoding_primary = edge.encoding_primary;
            root_label.encoding_secondary = edge.encoding_secondary;
        } else if (root_hop_count != 0) {
            throw std::logic_error(
                "a nonempty canonical root label has no parent edge");
        }
        labels_[root] = root_label;

        std::priority_queue<QueueEntry, std::vector<QueueEntry>,
                            WorseQueueEntry>
            queue;
        if (root_distance < strict_threshold) {
            queue.push(QueueEntry{root, labels_[root]});
        } else {
            // S2/S3 explicitly include head/tail even at a clamped equality.
            // Nonnegative arcs cannot return below the threshold, but scanning
            // this root is necessary to enumerate its boundary candidates.
            scan_vertex(graph, snapshot, root, strict_threshold, queue,
                        counters);
        }

        while (!queue.empty()) {
            QueueEntry entry = queue.top();
            queue.pop();
            ++counters.queue_pops;
            CompactLabel& current = labels_[entry.vertex];
            if (!same_queue_key(entry.label, current) || current.finalized) {
                continue;
            }
            current.finalized = true;
            strict_vertices_.push_back(entry.vertex);
            scan_vertex(graph, snapshot, entry.vertex, strict_threshold,
                        queue, counters);
        }
        std::sort(strict_vertices_.begin(), strict_vertices_.end());
    }

    [[nodiscard]] const CompactLabel& label(TheoremVertexId vertex) const {
        return labels_.at(vertex);
    }

    [[nodiscard]] const std::vector<TheoremVertexId>& strict_vertices()
        const noexcept {
        return strict_vertices_;
    }

    void set_path_macro(TheoremVertexId vertex, TheoremEdgeId edge) {
        if (!labels_.at(vertex).reachable()) {
            throw std::logic_error(
                "cannot attach a path macro to an unreachable label");
        }
        path_macro_[vertex] = edge;
    }

    [[nodiscard]] std::optional<TheoremEdgeId> path_macro(
        TheoremVertexId vertex) const {
        return path_macro_.at(vertex);
    }

private:
    void reset() {
        for (const TheoremVertexId vertex : touched_) {
            labels_[vertex] = CompactLabel{};
            path_macro_[vertex].reset();
        }
        touched_.clear();
        strict_vertices_.clear();
    }

    void touch(TheoremVertexId vertex) {
        if (!labels_[vertex].reachable()) {
            touched_.push_back(vertex);
        }
    }

    void scan_vertex(
        const TheoremGraph& graph, const SearchSnapshot& snapshot,
        TheoremVertexId vertex, double strict_threshold,
        std::priority_queue<QueueEntry, std::vector<QueueEntry>,
                            WorseQueueEntry>& queue,
        BoundedSearchCounters& counters) {
        const std::vector<TheoremEdgeId>& adjacency =
            reverse_ ? snapshot.incoming[vertex]
                     : snapshot.outgoing[vertex];
        for (const TheoremEdgeId edge_id : adjacency) {
            ++counters.edge_scans;
            const TheoremEdgeRecord& edge = graph.edge(edge_id);
            if (edge.is_negative_hop()) {
                continue;
            }
            const TheoremVertexId next = reverse_ ? edge.from : edge.to;
            CompactLabel candidate =
                extend_label(graph, labels_[vertex], edge_id);
            if (!better_label(candidate, labels_[next])) {
                continue;
            }
            const bool was_finalized = labels_[next].finalized;
            const bool queue_key_changed =
                !same_queue_key(candidate, labels_[next]);
            if (was_finalized && queue_key_changed) {
                throw std::logic_error(
                    "bounded Dijkstra improved a finalized label");
            }
            touch(next);
            candidate.finalized = was_finalized;
            labels_[next] = candidate;
            if (!labels_[next].finalized && queue_key_changed &&
                candidate.distance < strict_threshold) {
                queue.push(QueueEntry{next, candidate});
            }
        }
    }

    std::vector<CompactLabel> labels_;
    std::vector<std::optional<TheoremEdgeId>> path_macro_;
    std::vector<TheoremVertexId> touched_;
    std::vector<TheoremVertexId> strict_vertices_;
    bool reverse_ = false;
};

[[nodiscard]] bool close_weight(double left, double right) noexcept {
    if constexpr (runtime_proof_checks_enabled) {
        return left == right;
    }
    const double scale =
        std::max({1.0, std::fabs(left), std::fabs(right)});
    return std::fabs(left - right) <= 1e-10 * scale;
}

struct CandidateKey {
    TheoremVertexId from = 0;
    TheoremVertexId to = 0;
    TheoremEdgeRole role = TheoremEdgeRole::Real;
    TheoremEdgeVisibility visibility = TheoremEdgeVisibility::None;
    NegativeHopClass negative_hop = NegativeHopClass::Nonnegative;

    [[nodiscard]] bool operator<(const CandidateKey& other) const noexcept {
        return std::make_tuple(
                   from, to, static_cast<std::uint8_t>(role),
                   static_cast<std::uint8_t>(visibility),
                   static_cast<std::uint8_t>(negative_hop)) <
               std::make_tuple(
                   other.from, other.to,
                   static_cast<std::uint8_t>(other.role),
                   static_cast<std::uint8_t>(other.visibility),
                   static_cast<std::uint8_t>(other.negative_hop));
    }
};

struct PendingBoundary {
    TheoremBoundaryDirection direction = TheoremBoundaryDirection::Out;
    TheoremVertexId leaf = 0;
    TheoremVertexId interior_vertex = 0;
    TheoremEdgeId boundary_edge = 0;
    double canonical_distance = 0.0;
    std::optional<TheoremEdgeId> canonical_parent_edge;
    bool canonical = false;
};

struct CandidateContributor {
    std::size_t center = 0;
    TheoremShortcutFamily family = TheoremShortcutFamily::S2;
    std::optional<PendingBoundary> boundary;
};

struct EdgeCandidate {
    CandidateKey key;
    double weight = 0.0;
    std::vector<TheoremEdgeId> stored_witness;
    CanonicalSignature canonical_signature;
    CompactLabel ranking_label;
    std::vector<CandidateContributor> contributors;
    std::size_t winner = 0;
};

struct PendingPathMacro {
    TheoremEdgeId predicted_edge = 0;
    TheoremVertexId from = 0;
    TheoremVertexId to = 0;
    double weight = 0.0;
    CanonicalSignature canonical_signature;
    std::vector<TheoremEdgeId> replacement;
};

[[nodiscard]] NegativeHopClass sign_class(double weight) noexcept {
    return weight < 0.0 ? NegativeHopClass::Negative
                        : NegativeHopClass::Nonnegative;
}

void add_family_edge(TheoremShortcutCenterResult& center,
                     TheoremShortcutFamily family,
                     TheoremEdgeId edge) {
    switch (family) {
        case TheoremShortcutFamily::S2:
            center.s2_edges.push_back(edge);
            break;
        case TheoremShortcutFamily::S3:
            center.s3_edges.push_back(edge);
            break;
        case TheoremShortcutFamily::S4:
            center.s4_edges.push_back(edge);
            break;
        case TheoremShortcutFamily::S5:
            center.s5_edges.push_back(edge);
            break;
        case TheoremShortcutFamily::S6:
            center.s6_edges.push_back(edge);
            break;
    }
}

void increment_family_use(TheoremShortcutStats& stats,
                          TheoremShortcutFamily family) {
    switch (family) {
        case TheoremShortcutFamily::S2:
            ++stats.s2_uses;
            break;
        case TheoremShortcutFamily::S3:
            ++stats.s3_uses;
            break;
        case TheoremShortcutFamily::S4:
            ++stats.s4_uses;
            break;
        case TheoremShortcutFamily::S5:
            ++stats.s5_uses;
            break;
        case TheoremShortcutFamily::S6:
            ++stats.s6_uses;
            break;
    }
}

void deduplicate(std::vector<TheoremEdgeId>& edges) {
    std::sort(edges.begin(), edges.end());
    edges.erase(std::unique(edges.begin(), edges.end()), edges.end());
}

void append_tree_label(
    std::vector<TheoremShortcutTreeLabel>& labels,
    TheoremVertexId vertex, double distance,
    std::optional<TheoremEdgeId> parent_edge) {
    labels.push_back(
        TheoremShortcutTreeLabel{vertex, distance, parent_edge});
}

[[nodiscard]] InvariantTreeSpec make_tree_spec(
    const TheoremGraph& graph, const TheoremShortcutCenterResult& center,
    std::size_t level, InvariantTreeDirection direction) {
    const bool outgoing = direction == InvariantTreeDirection::Out;
    const std::vector<TheoremShortcutTreeLabel>& labels =
        outgoing ? center.out_tree : center.in_tree;
    std::set<TheoremEdgeId> tree_edges;
    bool all_objective = true;
    for (const TheoremShortcutTreeLabel& label : labels) {
        if (!label.parent_edge.has_value()) {
            continue;
        }
        tree_edges.insert(*label.parent_edge);
        all_objective = all_objective &&
                        edge_is_objective(graph.edge(*label.parent_edge));
    }

    InvariantTreeSpec spec;
    spec.direction = direction;
    spec.level = level;
    spec.root = center.tail;
    spec.steiner = *center.steiner;
    spec.delta = center.delta;
    if (outgoing) {
        spec.negative_head = center.head;
        spec.stable_negative_macros.push_back(center.negative_edge);
    }
    spec.tree_edges.assign(tree_edges.begin(), tree_edges.end());
    for (const TheoremBoundaryShortcutAssociation& boundary :
         center.boundaries) {
        if (boundary.canonical_tree_boundary &&
            ((outgoing && boundary.direction ==
                              TheoremBoundaryDirection::Out) ||
             (!outgoing && boundary.direction ==
                               TheoremBoundaryDirection::In))) {
            spec.boundary_shortcuts.push_back(
                InvariantBoundarySpec{boundary.leaf,
                                      boundary.shortcut_edge});
        }
    }
    spec.shortcut_role = all_objective ? TheoremEdgeRole::Real
                                       : TheoremEdgeRole::Auxiliary;
    spec.shortcut_visibility = default_visibility(spec.shortcut_role);
    return spec;
}

}  // namespace

std::vector<TheoremShortcutRequest> project_theorem_shortcut_requests(
    const MaterializedTheoremView& materialized,
    const std::vector<StrongMultiHopSearchResult>& searches) {
    std::vector<TheoremShortcutRequest> result;
    result.reserve(searches.size());
    for (const StrongMultiHopSearchResult& search : searches) {
        if (search.original_negative_edge >=
            materialized.theorem_edge_ids.size()) {
            throw std::out_of_range(
                "strong search names an edge outside its theorem "
                "projection");
        }
        TheoremShortcutRequest request(
            materialized.theorem_edge_ids[search.original_negative_edge],
            search.delta);
        request.has_multi_hop_supersets = true;
        request.multi_hop_in_superset = search.in;
        request.multi_hop_out_superset = search.out;
        result.push_back(std::move(request));
    }
    return result;
}

TheoremShortcutResult add_theorem_shortcuts(
    TheoremGraph& graph,
    const std::vector<TheoremShortcutRequest>& requests,
    std::size_t steiner_level) {
    if (!graph.negative_hops_frozen()) {
        throw std::invalid_argument(
            "theorem shortcutting requires frozen hop classifications");
    }
    if (steiner_level == 0) {
        throw std::invalid_argument(
            "a shortcut Steiner batch must have a positive level");
    }
    std::size_t previous_max_level = 0;
    for (TheoremVertexId vertex = 0; vertex < graph.vertex_count(); ++vertex) {
        previous_max_level =
            std::max(previous_max_level,
                     graph.vertex(vertex).steiner_level);
    }
    if (steiner_level <= previous_max_level) {
        throw std::invalid_argument(
            "a shortcut Steiner level must be newer than existing levels");
    }

    TheoremValidationOptions validation;
    // Full recursive expansion of every historical replacement is an
    // intentionally expensive debug operation.  The shortcut batch needs a
    // linear structural gate here; each newly installed replacement is then
    // transactionally DAG-checked by replace_edges_batch().
    validation.require_replacements_to_resolve_to_active_edges = false;
    graph.validate(validation).throw_if_invalid();
    const SearchSnapshot snapshot = snapshot_search_graph(graph);

    TheoremShortcutResult result;
    result.steiner_level = steiner_level;
    result.stats.requested_centers = requests.size();
    result.centers.resize(requests.size());

    std::set<TheoremEdgeId> requested_edges;
    std::vector<std::size_t> processed;
    processed.reserve(requests.size());
    for (std::size_t index = 0; index < requests.size(); ++index) {
        const TheoremShortcutRequest& request = requests[index];
        if (std::isnan(request.proposed_delta)) {
            throw std::invalid_argument("shortcut Delta cannot be NaN");
        }
        if (!requested_edges.insert(request.negative_edge).second) {
            throw std::invalid_argument(
                "a negative center was requested more than once");
        }
        const TheoremEdgeRecord& edge = graph.edge(request.negative_edge);
        if (!edge.active ||
            !has_visibility(edge.visibility,
                            TheoremEdgeVisibility::Search) ||
            edge.role != TheoremEdgeRole::Real ||
            !edge.is_negative_hop()) {
            throw std::invalid_argument(
                "shortcut center must be an active real frozen Search "
                "edge");
        }

        TheoremShortcutCenterResult& center = result.centers[index];
        center.negative_edge = request.negative_edge;
        center.tail = edge.from;
        center.head = edge.to;
        center.proposed_delta = request.proposed_delta;
        if (!(edge.weight < 0.0)) {
            center.skipped_neutralized = true;
            ++result.stats.skipped_neutralized;
            continue;
        }
        processed.push_back(index);
    }

    const TheoremVertexId first_steiner = graph.vertex_count();
    for (std::size_t order = 0; order < processed.size(); ++order) {
        result.centers[processed[order]].steiner = first_steiner + order;
    }

    std::map<CandidateKey, EdgeCandidate> candidates;
    auto add_candidate = [&](CandidateKey key, double weight,
                             std::vector<TheoremEdgeId> stored_witness,
                             CanonicalSignature canonical_signature,
                             CompactLabel ranking_label,
                             CandidateContributor contributor) {
        if (!std::isfinite(weight)) {
            throw std::overflow_error("shortcut candidate is not finite");
        }
        key.negative_hop = sign_class(weight);
        ++result.stats.raw_edge_candidates;
        increment_family_use(result.stats, contributor.family);
        auto found = candidates.find(key);
        if (found == candidates.end()) {
            EdgeCandidate candidate;
            candidate.key = key;
            candidate.weight = weight == 0.0 ? 0.0 : weight;
            candidate.stored_witness = std::move(stored_witness);
            candidate.canonical_signature = canonical_signature;
            candidate.ranking_label = ranking_label;
            candidate.contributors.push_back(std::move(contributor));
            candidates.emplace(key, std::move(candidate));
            return;
        }

        ++result.stats.parallel_candidates_merged;
        EdgeCandidate& retained = found->second;
        const std::size_t contributor_index = retained.contributors.size();
        retained.contributors.push_back(std::move(contributor));
        if (weight < retained.weight ||
            (weight == retained.weight &&
             canonical_rank_and_parent_less(
                 ranking_label, retained.ranking_label))) {
            retained.weight = weight == 0.0 ? 0.0 : weight;
            retained.stored_witness = std::move(stored_witness);
            retained.canonical_signature = canonical_signature;
            retained.ranking_label = ranking_label;
            retained.winner = contributor_index;
        }
    };

    BoundedSearchWorkspace incoming_workspace(graph.vertex_count());
    BoundedSearchWorkspace outgoing_workspace(graph.vertex_count());
    BoundedSearchCounters bounded_counters;
    std::vector<PendingPathMacro> path_macros;
    TheoremEdgeId next_path_macro = graph.edge_count();

    for (const std::size_t center_index : processed) {
        TheoremShortcutCenterResult& center = result.centers[center_index];
        const TheoremEdgeRecord& negative =
            graph.edge(center.negative_edge);
        const double upper = -negative.weight;
        if (!(center.proposed_delta > 0.0)) {
            center.delta = 0.0;
            center.clamped_to_lower = true;
        } else if (!(center.proposed_delta < upper)) {
            center.delta = upper;
            center.clamped_to_upper = true;
        } else {
            center.delta = center.proposed_delta;
        }

        incoming_workspace.run(
            graph, snapshot, center.tail, true, 0.0, true, 0,
            std::nullopt, center.delta, bounded_counters);
        outgoing_workspace.run(
            graph, snapshot, center.head, false, negative.weight,
            edge_is_objective(negative), 1, center.negative_edge,
            -center.delta, bounded_counters);

        // The label at tail represents the center edge tail -> head followed
        // by a nonnegative Search path head -> tail.  A negative label is
        // therefore a negative closed walk.  Require all_objective so that
        // this is a certificate in the Real objective, rather than a cycle
        // using an S6 or other auxiliary Search edge.  Every negative closed
        // walk contains a negative simple cycle.  Detect this before path
        // macros, Steiner vertices, or shortcut edges mutate the graph.
        const CompactLabel& return_to_tail =
            outgoing_workspace.label(center.tail);
        if (return_to_tail.reachable() &&
            return_to_tail.distance < 0.0 &&
            return_to_tail.all_objective) {
            result.objective_negative_cycle_detected = true;
            result.negative_cycle_center = center.negative_edge;
            result.stats.bounded_search_queue_pops =
                bounded_counters.queue_pops;
            result.stats.bounded_search_edge_scans =
                bounded_counters.edge_scans;
            return result;
        }
        center.in = incoming_workspace.strict_vertices();
        center.out = outgoing_workspace.strict_vertices();

        const TheoremShortcutRequest& request = requests[center_index];
        auto validate_superset = [&](const std::vector<TheoremVertexId>& set,
                                     const std::vector<TheoremVertexId>& super,
                                     const char* name) {
            if (!request.has_multi_hop_supersets) {
                return;
            }
            if (!std::is_sorted(super.begin(), super.end()) ||
                std::adjacent_find(super.begin(), super.end()) !=
                    super.end() ||
                (!super.empty() && super.back() >= graph.vertex_count())) {
                throw std::invalid_argument(
                    std::string("projected strong ") + name +
                    " superset must be sorted, unique, and in range");
            }
            for (const TheoremVertexId vertex : set) {
                if (!std::binary_search(super.begin(), super.end(), vertex)) {
                    throw std::logic_error(
                        std::string("bounded direct ") + name +
                        " search escaped its Lemma 4.8 superset");
                }
            }
        };
        validate_superset(center.in, request.multi_hop_in_superset, "in");
        validate_superset(center.out, request.multi_hop_out_superset, "out");

        for (const TheoremVertexId vertex : center.in) {
            const CompactLabel& label = incoming_workspace.label(vertex);
            append_tree_label(center.in_tree, vertex,
                              label.distance, label.parent_edge);
        }
        append_tree_label(center.in_tree, center.tail, 0.0,
                          std::nullopt);
        for (const TheoremVertexId vertex : center.out) {
            const CompactLabel& label = outgoing_workspace.label(vertex);
            append_tree_label(center.out_tree, vertex,
                              label.distance, label.parent_edge);
        }
        const CompactLabel& head_label =
            outgoing_workspace.label(center.head);
        if (!head_label.reachable()) {
            throw std::logic_error(
                "a negative center has no one-hop path to its head");
        }
        append_tree_label(center.out_tree, center.head,
                          head_label.distance,
                          center.negative_edge);

        // Build a persistent O(1)-fan-in provenance DAG over each compact
        // predecessor tree.  IDs are predicted now and materialized before
        // shortcut edges below.  A macro is immediately retired to its
        // one-edge-plus-parent replacement, so it never enters any graph
        // view while later witnesses can still reference/expand it.
        outgoing_workspace.set_path_macro(center.head,
                                          center.negative_edge);
        std::vector<TheoremVertexId> out_macro_vertices = center.out;
        if (!std::binary_search(out_macro_vertices.begin(),
                                out_macro_vertices.end(), center.head)) {
            out_macro_vertices.push_back(center.head);
        }
        std::sort(out_macro_vertices.begin(), out_macro_vertices.end(),
                  [&](TheoremVertexId left, TheoremVertexId right) {
                      const CompactLabel& left_label =
                          outgoing_workspace.label(left);
                      const CompactLabel& right_label =
                          outgoing_workspace.label(right);
                      return std::make_pair(left_label.hop_count, left) <
                             std::make_pair(right_label.hop_count, right);
                  });
        for (const TheoremVertexId vertex : out_macro_vertices) {
            if (vertex == center.head) {
                continue;
            }
            const CompactLabel& label = outgoing_workspace.label(vertex);
            if (!label.parent_edge.has_value()) {
                throw std::logic_error(
                    "an outgoing compact tree node has no parent");
            }
            const TheoremEdgeRecord& parent_edge =
                graph.edge(*label.parent_edge);
            const std::optional<TheoremEdgeId> prefix =
                outgoing_workspace.path_macro(parent_edge.from);
            if (!prefix.has_value()) {
                throw std::logic_error(
                    "an outgoing compact path macro lost its prefix");
            }
            if (next_path_macro ==
                std::numeric_limits<TheoremEdgeId>::max()) {
                throw std::overflow_error(
                    "too many compact path-certificate edges");
            }
            const TheoremEdgeId macro = next_path_macro++;
            path_macros.push_back(PendingPathMacro{
                macro, center.tail, vertex, label.distance,
                label.canonical_signature,
                {*prefix, *label.parent_edge}});
            outgoing_workspace.set_path_macro(vertex, macro);
        }

        std::vector<TheoremVertexId> in_macro_vertices = center.in;
        std::sort(in_macro_vertices.begin(), in_macro_vertices.end(),
                  [&](TheoremVertexId left, TheoremVertexId right) {
                      const CompactLabel& left_label =
                          incoming_workspace.label(left);
                      const CompactLabel& right_label =
                          incoming_workspace.label(right);
                      return std::make_pair(left_label.hop_count, left) <
                             std::make_pair(right_label.hop_count, right);
                  });
        for (const TheoremVertexId vertex : in_macro_vertices) {
            if (vertex == center.tail) {
                continue;
            }
            const CompactLabel& label = incoming_workspace.label(vertex);
            if (!label.parent_edge.has_value()) {
                throw std::logic_error(
                    "an incoming compact tree node has no parent");
            }
            const TheoremEdgeRecord& parent_edge =
                graph.edge(*label.parent_edge);
            if (parent_edge.to == center.tail) {
                incoming_workspace.set_path_macro(vertex,
                                                  *label.parent_edge);
                continue;
            }
            const std::optional<TheoremEdgeId> suffix =
                incoming_workspace.path_macro(parent_edge.to);
            if (!suffix.has_value()) {
                throw std::logic_error(
                    "an incoming compact path macro lost its suffix");
            }
            if (next_path_macro ==
                std::numeric_limits<TheoremEdgeId>::max()) {
                throw std::overflow_error(
                    "too many compact path-certificate edges");
            }
            const TheoremEdgeId macro = next_path_macro++;
            path_macros.push_back(PendingPathMacro{
                macro, vertex, center.tail, label.distance,
                label.canonical_signature,
                {*label.parent_edge, *suffix}});
            incoming_workspace.set_path_macro(vertex, macro);
        }

        const TheoremVertexId steiner = *center.steiner;
        std::vector<TheoremVertexId> out_vertices = center.out;
        if (!std::binary_search(center.out.begin(), center.out.end(),
                                center.head)) {
            out_vertices.push_back(center.head);
        }
        for (const TheoremVertexId interior : out_vertices) {
            const CompactLabel& prefix =
                outgoing_workspace.label(interior);
            if (!prefix.reachable()) {
                continue;
            }
            for (const TheoremEdgeId boundary_edge :
                 snapshot.outgoing[interior]) {
                const TheoremEdgeRecord& boundary =
                    graph.edge(boundary_edge);
                const double shifted = checked_weight(
                    static_cast<long double>(prefix.distance) +
                        static_cast<long double>(center.delta) +
                        static_cast<long double>(boundary.weight),
                    "an S2 weight overflowed");
                if (shifted < 0.0) {
                    continue;
                }
                const TheoremEdgeRole role =
                    prefix.all_objective && edge_is_objective(boundary)
                        ? TheoremEdgeRole::Real
                        : TheoremEdgeRole::Auxiliary;
                const CompactLabel boundary_rank =
                    extend_label(graph, prefix, boundary_edge);
                PendingBoundary association;
                association.direction = TheoremBoundaryDirection::Out;
                association.leaf = boundary.to;
                association.interior_vertex = interior;
                association.boundary_edge = boundary_edge;
                const CompactLabel& leaf_label =
                    outgoing_workspace.label(boundary.to);
                association.canonical_distance = leaf_label.distance;
                association.canonical_parent_edge =
                    leaf_label.parent_edge;
                association.canonical =
                    !std::binary_search(center.out.begin(), center.out.end(),
                                        boundary.to) &&
                    boundary.to != center.head && leaf_label.reachable() &&
                    leaf_label.parent_edge == boundary_edge &&
                    same_canonical_rank(boundary_rank, leaf_label) &&
                    close_weight(
                        checked_weight(
                            static_cast<long double>(prefix.distance) +
                                static_cast<long double>(boundary.weight),
                            "an S2 boundary distance overflowed"),
                        leaf_label.distance);
                add_candidate(
                    CandidateKey{steiner, boundary.to, role,
                                 default_visibility(role),
                                 NegativeHopClass::Nonnegative},
                    shifted, {}, boundary_rank.canonical_signature,
                    boundary_rank,
                    CandidateContributor{center_index,
                                         TheoremShortcutFamily::S2,
                                         std::move(association)});
            }
        }

        std::vector<TheoremVertexId> in_vertices = center.in;
        if (!std::binary_search(center.in.begin(), center.in.end(),
                                center.tail)) {
            in_vertices.push_back(center.tail);
        }
        for (const TheoremVertexId interior : in_vertices) {
            const CompactLabel& suffix =
                incoming_workspace.label(interior);
            if (!suffix.reachable()) {
                continue;
            }
            for (const TheoremEdgeId boundary_edge :
                 snapshot.incoming[interior]) {
                const TheoremEdgeRecord& boundary =
                    graph.edge(boundary_edge);
                const double shifted = checked_weight(
                    static_cast<long double>(boundary.weight) +
                        static_cast<long double>(suffix.distance) -
                        static_cast<long double>(center.delta),
                    "an S3 weight overflowed");
                if (shifted < 0.0) {
                    continue;
                }
                const TheoremEdgeRole role =
                    suffix.all_objective && edge_is_objective(boundary)
                        ? TheoremEdgeRole::Real
                        : TheoremEdgeRole::Auxiliary;
                const CompactLabel boundary_rank =
                    extend_label(graph, suffix, boundary_edge);
                PendingBoundary association;
                association.direction = TheoremBoundaryDirection::In;
                association.leaf = boundary.from;
                association.interior_vertex = interior;
                association.boundary_edge = boundary_edge;
                const CompactLabel& leaf_label =
                    incoming_workspace.label(boundary.from);
                association.canonical_distance = leaf_label.distance;
                association.canonical_parent_edge =
                    leaf_label.parent_edge;
                association.canonical =
                    !std::binary_search(center.in.begin(), center.in.end(),
                                        boundary.from) &&
                    boundary.from != center.tail &&
                    leaf_label.reachable() &&
                    leaf_label.parent_edge == boundary_edge &&
                    same_canonical_rank(boundary_rank, leaf_label) &&
                    close_weight(
                        checked_weight(
                            static_cast<long double>(boundary.weight) +
                                static_cast<long double>(suffix.distance),
                            "an S3 boundary distance overflowed"),
                        leaf_label.distance);
                add_candidate(
                    CandidateKey{boundary.from, steiner, role,
                                 default_visibility(role),
                                 NegativeHopClass::Nonnegative},
                    shifted, {}, boundary_rank.canonical_signature,
                    boundary_rank,
                    CandidateContributor{center_index,
                                         TheoremShortcutFamily::S3,
                                         std::move(association)});
            }
        }

        for (const TheoremVertexId vertex : center.out) {
            if (!snapshot.frozen_outgoing[vertex].has_value()) {
                continue;
            }
            const TheoremEdgeId second_negative =
                *snapshot.frozen_outgoing[vertex];
            const TheoremEdgeRecord& second =
                graph.edge(second_negative);
            const std::optional<TheoremEdgeId> prefix =
                outgoing_workspace.path_macro(vertex);
            if (!prefix.has_value()) {
                throw std::logic_error(
                    "an S4 witness lost its compact prefix macro");
            }
            const std::vector<TheoremEdgeId> witness =
                {*prefix, second_negative};
            const double weight = checked_weight(
                static_cast<long double>(
                    outgoing_workspace.label(vertex).distance) +
                    static_cast<long double>(second.weight),
                "an S4 weight overflowed");
            const TheoremEdgeRole role =
                outgoing_workspace.label(vertex).all_objective &&
                        edge_is_objective(second)
                    ? TheoremEdgeRole::Real
                    : TheoremEdgeRole::Auxiliary;
            const CompactLabel ranking = extend_label(
                graph, outgoing_workspace.label(vertex), second_negative);
            add_candidate(
                CandidateKey{center.tail, second.to, role,
                             default_visibility(role), sign_class(weight)},
                weight, witness, ranking.canonical_signature, ranking,
                CandidateContributor{center_index,
                                     TheoremShortcutFamily::S4,
                                     std::nullopt});
        }

        for (const TheoremVertexId vertex : center.in) {
            if (!snapshot.frozen_incoming[vertex].has_value()) {
                continue;
            }
            const TheoremEdgeId first_negative =
                *snapshot.frozen_incoming[vertex];
            const TheoremEdgeRecord& first =
                graph.edge(first_negative);
            std::vector<TheoremEdgeId> witness;
            if (vertex == center.tail) {
                // The direct incoming search represents the empty path at
                // its root.  This case matters for a valid frozen negative
                // self-loop: S5 consists of the first and center negative
                // edges with no suffix macro between them.
                witness = {first_negative, center.negative_edge};
            } else {
                const std::optional<TheoremEdgeId> suffix =
                    incoming_workspace.path_macro(vertex);
                if (!suffix.has_value()) {
                    throw std::logic_error(
                        "an S5 witness lost its compact suffix macro");
                }
                witness =
                    {first_negative, *suffix, center.negative_edge};
            }
            const double weight = checked_weight(
                static_cast<long double>(first.weight) +
                    static_cast<long double>(
                        incoming_workspace.label(vertex).distance) +
                    static_cast<long double>(negative.weight),
                "an S5 weight overflowed");
            const TheoremEdgeRole role =
                edge_is_objective(first) &&
                        incoming_workspace.label(vertex).all_objective &&
                        edge_is_objective(negative)
                    ? TheoremEdgeRole::Real
                    : TheoremEdgeRole::Auxiliary;
            CompactLabel ranking = extend_label(
                graph, incoming_workspace.label(vertex), first_negative);
            ranking = extend_label(graph, ranking, center.negative_edge);
            add_candidate(
                CandidateKey{first.from, center.head, role,
                             default_visibility(role), sign_class(weight)},
                weight, witness, ranking.canonical_signature, ranking,
                CandidateContributor{center_index,
                                     TheoremShortcutFamily::S5,
                                     std::nullopt});
        }

        const TheoremEdgeRole auxiliary = TheoremEdgeRole::Auxiliary;
        const TheoremEdgeVisibility auxiliary_visibility =
            default_visibility(auxiliary);
        CompactLabel structural_rank;
        structural_rank.distance = 0.0;
        structural_rank.all_objective = false;
        structural_rank.hop_count = 1;
        structural_rank.canonical_signature =
            canonical_auxiliary_structural_signature();
        add_candidate(
            CandidateKey{steiner, center.tail, auxiliary,
                         auxiliary_visibility,
                         NegativeHopClass::Nonnegative},
            center.delta, {}, structural_rank.canonical_signature,
            structural_rank,
            CandidateContributor{center_index,
                                 TheoremShortcutFamily::S6,
                                 std::nullopt});
        add_candidate(
            CandidateKey{center.head, steiner, auxiliary,
                         auxiliary_visibility,
                         NegativeHopClass::Nonnegative},
            checked_weight(
                -static_cast<long double>(negative.weight) -
                    static_cast<long double>(center.delta),
                "an S6 reverse-anchor weight overflowed"),
            {}, structural_rank.canonical_signature, structural_rank,
            CandidateContributor{center_index,
                                 TheoremShortcutFamily::S6,
                                 std::nullopt});
        if (center.clamped_to_lower) {
            add_candidate(
                CandidateKey{center.tail, steiner, auxiliary,
                             auxiliary_visibility,
                             NegativeHopClass::Nonnegative},
                0.0, {}, structural_rank.canonical_signature,
                structural_rank,
                CandidateContributor{center_index,
                                     TheoremShortcutFamily::S6,
                                     std::nullopt});
        }
        if (center.clamped_to_upper) {
            add_candidate(
                CandidateKey{steiner, center.head, auxiliary,
                             auxiliary_visibility,
                             NegativeHopClass::Nonnegative},
                0.0, {}, structural_rank.canonical_signature,
                structural_rank,
                CandidateContributor{center_index,
                                     TheoremShortcutFamily::S6,
                                     std::nullopt});
        }
    }

    result.stats.bounded_search_queue_pops = bounded_counters.queue_pops;
    result.stats.bounded_search_edge_scans = bounded_counters.edge_scans;
    if (processed.empty()) {
        return result;
    }

    result.generation = graph.advance_generation();
    for (const std::size_t center_index : processed) {
        const TheoremVertexId added =
            graph.add_steiner_vertex(steiner_level);
        if (added != *result.centers[center_index].steiner) {
            throw std::logic_error(
                "theorem graph did not preserve predicted Steiner IDs");
        }
        ++result.stats.steiner_vertices_added;
    }

    std::vector<TheoremEdgeReplacementRequest> macro_replacements;
    macro_replacements.reserve(path_macros.size());
    for (const PendingPathMacro& pending : path_macros) {
        TheoremEdgeSpec spec;
        spec.from = pending.from;
        spec.to = pending.to;
        spec.weight = pending.weight;
        spec.role = TheoremEdgeRole::Auxiliary;
        spec.canonical_signature = pending.canonical_signature;
        const TheoremEdgeId edge = graph.add_edge(std::move(spec));
        if (edge != pending.predicted_edge) {
            throw std::logic_error(
                "compact path-certificate edge prediction diverged");
        }
        macro_replacements.push_back(
            TheoremEdgeReplacementRequest{edge, pending.replacement});
        ++result.stats.edges_added;
        ++result.stats.auxiliary_edges_added;
        ++result.stats.certificate_macro_edges_added;
    }
    graph.replace_edges_batch(std::move(macro_replacements));

    for (auto& [key, candidate] : candidates) {
        TheoremEdgeSpec spec;
        spec.from = key.from;
        spec.to = key.to;
        spec.weight = candidate.weight;
        spec.role = key.role;
        spec.visibility = key.visibility;
        spec.negative_hop = key.negative_hop;
        spec.witness = candidate.stored_witness;
        spec.canonical_signature = candidate.canonical_signature;
        const TheoremEdgeId edge = graph.add_edge(std::move(spec));
        ++result.stats.edges_added;
        if (key.role == TheoremEdgeRole::Real) {
            ++result.stats.real_edges_added;
        } else {
            ++result.stats.auxiliary_edges_added;
        }
        if (!candidate.stored_witness.empty()) {
            ++result.stats.witnessed_edges_added;
        }

        for (std::size_t contributor_index = 0;
             contributor_index < candidate.contributors.size();
             ++contributor_index) {
            const CandidateContributor& contributor =
                candidate.contributors[contributor_index];
            TheoremShortcutCenterResult& center =
                result.centers[contributor.center];
            add_family_edge(center, contributor.family, edge);
            if (!contributor.boundary.has_value()) {
                continue;
            }
            const PendingBoundary& pending = *contributor.boundary;
            const bool selected = contributor_index == candidate.winner;
            center.boundaries.push_back(
                TheoremBoundaryShortcutAssociation{
                    pending.direction,
                    pending.leaf,
                    pending.interior_vertex,
                    pending.boundary_edge,
                    edge,
                    selected,
                    selected && pending.canonical,
                });
            if (selected && pending.canonical) {
                std::vector<TheoremShortcutTreeLabel>& labels =
                    pending.direction == TheoremBoundaryDirection::Out
                        ? center.out_tree
                        : center.in_tree;
                append_tree_label(
                    labels, pending.leaf, pending.canonical_distance,
                    pending.canonical_parent_edge);
            }
        }
    }

    for (const std::size_t center_index : processed) {
        TheoremShortcutCenterResult& center = result.centers[center_index];
        deduplicate(center.s2_edges);
        deduplicate(center.s3_edges);
        deduplicate(center.s4_edges);
        deduplicate(center.s5_edges);
        deduplicate(center.s6_edges);
        const auto canonicalize_tree_labels = [](
            std::vector<TheoremShortcutTreeLabel>& labels) {
            std::stable_sort(
                labels.begin(), labels.end(),
                [](const TheoremShortcutTreeLabel& left,
                   const TheoremShortcutTreeLabel& right) {
                    return left.vertex < right.vertex;
                });
            labels.erase(
                std::unique(
                    labels.begin(), labels.end(),
                    [](const TheoremShortcutTreeLabel& left,
                       const TheoremShortcutTreeLabel& right) {
                        return left.vertex == right.vertex;
                    }),
                labels.end());
        };
        canonicalize_tree_labels(center.in_tree);
        canonicalize_tree_labels(center.out_tree);
        result.stats.compact_tree_labels +=
            center.in_tree.size() + center.out_tree.size();
        center.out_tree_spec = make_tree_spec(
            graph, center, steiner_level, InvariantTreeDirection::Out);
        center.in_tree_spec = make_tree_spec(
            graph, center, steiner_level, InvariantTreeDirection::In);
    }

    result.stats.processed_centers = processed.size();
    return result;
}

}  // namespace albf
