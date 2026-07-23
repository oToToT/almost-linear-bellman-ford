#include "albf/invariant.hpp"

#include "albf/config.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <map>
#include <queue>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>

namespace albf {
namespace {

constexpr double weight_tolerance = 1e-9;

[[nodiscard]] bool close_weight(double left, double right) noexcept {
    if constexpr (runtime_proof_checks_enabled) {
        return left == right;
    }
    const double scale =
        std::max({1.0, std::fabs(left), std::fabs(right)});
    return std::fabs(left - right) <= weight_tolerance * scale;
}

[[nodiscard]] double checked_sum(double left, double right,
                                 const char* what) {
    const long double value = static_cast<long double>(left) +
                              static_cast<long double>(right);
    const long double limit =
        static_cast<long double>(std::numeric_limits<double>::max());
    if (!std::isfinite(value) || value > limit || value < -limit) {
        throw std::overflow_error(what);
    }
    return static_cast<double>(value);
}

}  // namespace

struct MaintainInvariant::Impl {
    struct Node {
        InvariantNodeId id = 0;
        TheoremVertexId vertex = 0;
        bool live = true;
        std::optional<InvariantNodeId> parent;
        std::optional<std::size_t> position_in_parent;
        std::optional<InvariantOccurrenceId> parent_occurrence;
        std::vector<InvariantNodeId> children;
        std::optional<TheoremEdgeId> boundary_shortcut;
    };

    struct Occurrence {
        InvariantOccurrenceId id = 0;
        InvariantTreeId tree = 0;
        InvariantNodeId child = 0;
        TheoremEdgeId edge = 0;
        bool live = true;
    };

    struct Tree {
        InvariantTreeId id = 0;
        InvariantTreeDirection direction = InvariantTreeDirection::Out;
        std::size_t level = 0;
        TheoremVertexId root = 0;
        TheoremVertexId steiner = 0;
        double delta = 0.0;
        std::optional<TheoremVertexId> negative_head;
        TheoremEdgeRole shortcut_role = TheoremEdgeRole::Real;
        TheoremEdgeVisibility shortcut_visibility =
            default_visibility(TheoremEdgeRole::Real);
        std::vector<Node> nodes;
        std::unordered_map<TheoremVertexId, InvariantNodeId> live_vertex;
    };

    struct TreeTraversalFrame {
        InvariantNodeId node = 0;
        std::size_t next_child = 0;
    };

    explicit Impl(TheoremGraph& input, bool validate)
        : graph(&input), validate_after_mutation(validate) {}

    TheoremGraph* graph = nullptr;
    bool validate_after_mutation = true;
    std::vector<Tree> trees;
    std::vector<Occurrence> occurrences;
    std::vector<std::vector<InvariantOccurrenceId>> reverse_users;
    std::unordered_set<TheoremEdgeId> stable_negative_macros;
    std::unordered_map<TheoremEdgeId,
                       std::pair<InvariantTreeId, InvariantNodeId>>
        boundary_owner;
    std::vector<std::uint64_t> replacement_scratch_stamp;
    std::vector<std::uint8_t> replacement_scratch_state;
    std::vector<std::uint8_t> replacement_scratch_count;
    std::uint64_t replacement_scratch_epoch = 0;

    [[nodiscard]] std::uint64_t begin_replacement_scratch() {
        const std::size_t edge_count = graph->edge_count();
        replacement_scratch_stamp.resize(edge_count, 0U);
        replacement_scratch_state.resize(edge_count, 0U);
        replacement_scratch_count.resize(edge_count, 0U);
        ++replacement_scratch_epoch;
        if (replacement_scratch_epoch == 0U) {
            // Clearing on epoch wrap keeps ordinary calls proportional to the
            // reached replacement closure rather than all graph history.
            std::fill(replacement_scratch_stamp.begin(),
                      replacement_scratch_stamp.end(), 0U);
            replacement_scratch_epoch = 1U;
        }
        return replacement_scratch_epoch;
    }

    [[nodiscard]] std::uint8_t replacement_state(
        TheoremEdgeId edge, std::uint64_t epoch) const noexcept {
        return replacement_scratch_stamp[edge] == epoch
                   ? replacement_scratch_state[edge]
                   : 0U;
    }

    void set_replacement_state(TheoremEdgeId edge, std::uint64_t epoch,
                               std::uint8_t state) noexcept {
        replacement_scratch_stamp[edge] = epoch;
        replacement_scratch_state[edge] = state;
    }

    void ensure_reverse_size() {
        if (reverse_users.size() < graph->edge_count()) {
            reverse_users.resize(graph->edge_count());
        }
    }

    [[nodiscard]] InvariantOccurrenceId add_occurrence(
        InvariantTreeId tree_id, InvariantNodeId child,
        TheoremEdgeId edge) {
        ensure_reverse_size();
        const InvariantOccurrenceId id = occurrences.size();
        occurrences.push_back(Occurrence{id, tree_id, child, edge, true});
        reverse_users[edge].push_back(id);
        trees[tree_id].nodes[child].parent_occurrence = id;
        return id;
    }

    void retire_occurrence(InvariantOccurrenceId id) {
        if (id >= occurrences.size() || !occurrences[id].live) {
            throw std::logic_error("tree occurrence is already retired");
        }
        occurrences[id].live = false;
    }

    void remove_child(Tree& tree, InvariantNodeId parent,
                      InvariantNodeId child) {
        std::vector<InvariantNodeId>& children = tree.nodes[parent].children;
        Node& child_record = tree.nodes[child];
        if (child_record.parent != parent ||
            !child_record.position_in_parent.has_value() ||
            *child_record.position_in_parent >= children.size() ||
            children[*child_record.position_in_parent] != child) {
            throw std::logic_error("tree child list is inconsistent");
        }
        const std::size_t position = *child_record.position_in_parent;
        const InvariantNodeId moved = children.back();
        children[position] = moved;
        children.pop_back();
        if (moved != child) {
            tree.nodes[moved].position_in_parent = position;
        }
    }

    [[nodiscard]] TheoremEdgeId parent_edge(const Tree& tree,
                                             InvariantNodeId node) const {
        const Node& record = tree.nodes[node];
        if (!record.parent_occurrence.has_value()) {
            throw std::logic_error("non-root tree node has no parent edge");
        }
        const Occurrence& occurrence = occurrences[*record.parent_occurrence];
        if (!occurrence.live || occurrence.tree != tree.id ||
            occurrence.child != node) {
            throw std::logic_error("tree parent occurrence is inconsistent");
        }
        return occurrence.edge;
    }

    [[nodiscard]] std::vector<double> distances(const Tree& tree) const {
        std::vector<double> result(tree.nodes.size(),
                                   std::numeric_limits<double>::infinity());
        const auto root_found = tree.live_vertex.find(tree.root);
        if (root_found == tree.live_vertex.end()) {
            throw std::logic_error("maintained tree lost its root");
        }
        result[root_found->second] = 0.0;

        std::vector<TreeTraversalFrame> stack;
        stack.reserve(tree.live_vertex.size());
        stack.push_back(TreeTraversalFrame{root_found->second, 0});
        while (!stack.empty()) {
            TreeTraversalFrame& frame = stack.back();
            const InvariantNodeId parent = frame.node;
            if (frame.next_child == tree.nodes[parent].children.size()) {
                stack.pop_back();
                continue;
            }

            const InvariantNodeId child =
                tree.nodes[parent].children[frame.next_child++];
            if (!tree.nodes[child].live ||
                tree.nodes[child].parent != parent ||
                !tree.nodes[child].position_in_parent.has_value() ||
                *tree.nodes[child].position_in_parent !=
                    frame.next_child - 1) {
                throw std::logic_error(
                    "maintained tree contains a broken child link");
            }
            const TheoremEdgeId edge_id = parent_edge(tree, child);
            const TheoremEdgeRecord& edge = graph->edge(edge_id);
            // Inactive logical edges retain their endpoint weight in
            // TheoremGraph.  Reading that weight here is intentional:
            // repair_tree() needs the pre-splice distances in order to
            // validate an equal-weight replacement.  Validation rejects
            // every such occurrence after repair unless it is a registered
            // stable negative macro.
            result[child] = checked_sum(
                result[parent], edge.weight,
                "maintained tree distance is outside double range");
            stack.push_back(TreeTraversalFrame{child, 0});
        }
        return result;
    }

    [[nodiscard]] std::vector<CanonicalSignature> canonical_signatures(
        const Tree& tree) const {
        std::vector<CanonicalSignature> result(
            tree.nodes.size(), canonical_zero_signature());
        const auto root_found = tree.live_vertex.find(tree.root);
        if (root_found == tree.live_vertex.end()) {
            throw std::logic_error("maintained tree lost its root");
        }

        std::vector<TreeTraversalFrame> stack;
        stack.reserve(tree.live_vertex.size());
        stack.push_back(TreeTraversalFrame{root_found->second, 0});
        while (!stack.empty()) {
            TreeTraversalFrame& frame = stack.back();
            const InvariantNodeId parent = frame.node;
            if (frame.next_child == tree.nodes[parent].children.size()) {
                stack.pop_back();
                continue;
            }
            const InvariantNodeId child =
                tree.nodes[parent].children[frame.next_child++];
            result[child] = canonical_signature_add(
                result[parent],
                graph->edge(parent_edge(tree, child)).canonical_signature);
            stack.push_back(TreeTraversalFrame{child, 0});
        }
        return result;
    }

    InvariantNodeId create_node(Tree& tree, TheoremVertexId vertex,
                                MaintainInvariantStats& stats) {
        if (tree.live_vertex.count(vertex) != 0U) {
            throw std::logic_error(
                "canonical maintained tree would duplicate a vertex");
        }
        if (graph->vertex(vertex).steiner_level >= tree.level) {
            throw std::logic_error(
                "replacement path escapes the tree's lower levels");
        }
        const InvariantNodeId id = tree.nodes.size();
        tree.nodes.push_back(Node{id, vertex, true, std::nullopt,
                                  std::nullopt, std::nullopt, {},
                                  std::nullopt});
        tree.live_vertex.emplace(vertex, id);
        ++stats.inserted_tree_nodes;
        return id;
    }

    void attach_new_parent(Tree& tree, InvariantNodeId parent,
                           InvariantNodeId child, TheoremEdgeId edge) {
        Node& child_record = tree.nodes[child];
        if (child_record.parent.has_value() ||
            child_record.position_in_parent.has_value() ||
            child_record.parent_occurrence.has_value()) {
            throw std::logic_error("tree node already has a parent");
        }
        child_record.parent = parent;
        child_record.position_in_parent =
            tree.nodes[parent].children.size();
        tree.nodes[parent].children.push_back(child);
        static_cast<void>(add_occurrence(tree.id, child, edge));
    }

    struct PendingRepair {
        InvariantNodeId child = 0;
        TheoremEdgeId edge = 0;
    };

    struct CachedTreeSegment {
        InvariantNodeId start = 0;
        InvariantNodeId terminal = 0;
    };

    using TreeSegmentCache =
        std::unordered_map<TheoremEdgeId, CachedTreeSegment>;

    // Validate the union of the requested replacement closures before
    // splice_occurrence() changes the tree.  Coloring the union, rather than
    // resolving each logical root independently, scans every reachable
    // replacement record once and preserves the old guarantee that a missing
    // leaf or a dependency cycle is reported before its occurrence is
    // detached.
    void validate_replacement_closure(
        const std::vector<PendingRepair>& repairs,
        MaintainInvariantStats& stats) {
        if (repairs.empty()) {
            return;
        }
        struct Frame {
            TheoremEdgeId edge = 0;
            std::size_t next_child = 0;
        };

        // 0 = unseen, 1 = on the explicit DFS stack, 2 = completely checked.
        const std::uint64_t epoch = begin_replacement_scratch();
        std::vector<Frame> stack;

        auto enter = [&](TheoremEdgeId edge_id) {
            if (edge_id >= graph->edge_count()) {
                throw std::logic_error(
                    "replacement references a nonexistent edge");
            }
            const TheoremEdgeRecord& edge = graph->edge(edge_id);
            if (edge.active) {
                if (edge.is_negative_hop()) {
                    throw std::logic_error(
                        "a nonnegative shortcut replacement acquired a "
                        "negative hop");
                }
                set_replacement_state(edge_id, epoch, 2U);
                return;
            }
            if (edge.replacement.empty()) {
                throw std::logic_error(
                    "inactive tree edge has no replacement path");
            }
            set_replacement_state(edge_id, epoch, 1U);
            stack.push_back(Frame{edge_id, 0});
        };

        for (const PendingRepair& repair : repairs) {
            if (replacement_state(repair.edge, epoch) == 2U) {
                continue;
            }
            if (replacement_state(repair.edge, epoch) == 1U) {
                throw std::logic_error(
                    "replacement dependency cycle reached tree maintenance");
            }
            enter(repair.edge);
            while (!stack.empty()) {
                Frame& frame = stack.back();
                const TheoremEdgeRecord& edge = graph->edge(frame.edge);
                if (frame.next_child == edge.replacement.size()) {
                    set_replacement_state(frame.edge, epoch, 2U);
                    stack.pop_back();
                    continue;
                }

                const TheoremEdgeId child =
                    edge.replacement[frame.next_child++];
                ++stats.replacement_dag_arcs_examined;
                if (child >= graph->edge_count()) {
                    throw std::logic_error(
                        "replacement references a nonexistent edge");
                }
                if (replacement_state(child, epoch) == 1U) {
                    throw std::logic_error(
                        "replacement dependency cycle reached tree "
                        "maintenance");
                }
                if (replacement_state(child, epoch) == 2U) {
                    continue;
                }
                enter(child);
            }
        }
    }

    void splice_occurrence(Tree& tree, InvariantNodeId old_child,
                           TheoremEdgeId logical_edge,
                           std::vector<double>& working_distance,
                           std::vector<CanonicalSignature>&
                               working_signature,
                           TreeSegmentCache& segment_cache,
                           MaintainInvariantStats& stats) {
        Node& child_record = tree.nodes[old_child];
        if (!child_record.parent.has_value() ||
            !child_record.parent_occurrence.has_value()) {
            throw std::logic_error("cannot splice a root occurrence");
        }
        const InvariantNodeId old_parent = *child_record.parent;
        const InvariantOccurrenceId old_occurrence =
            *child_record.parent_occurrence;
        if (occurrences[old_occurrence].edge != logical_edge) {
            throw std::logic_error(
                "tree occurrence changed during replacement repair");
        }

        remove_child(tree, old_parent, old_child);
        retire_occurrence(old_occurrence);
        child_record.parent.reset();
        child_record.position_in_parent.reset();
        child_record.parent_occurrence.reset();

        struct ExpansionFrame {
            TheoremEdgeId edge = 0;
            std::size_t next_child = 0;
            InvariantNodeId start = 0;
            bool cacheable = true;
        };

        InvariantNodeId current = old_parent;
        double current_distance = working_distance[current];
        CanonicalSignature current_signature =
            working_signature[current];
        std::vector<ExpansionFrame> stack;
        stack.push_back(ExpansionFrame{logical_edge, 0, current, true});
        while (!stack.empty()) {
            const TheoremEdgeId owner_id = stack.back().edge;
            const TheoremEdgeRecord& owner = graph->edge(owner_id);
            if (stack.back().next_child == owner.replacement.size()) {
                const ExpansionFrame completed = stack.back();
                stack.pop_back();
                if (completed.cacheable) {
                    // A completed cacheable expansion is now an exact path of
                    // active tree occurrences.  This remains valid for the
                    // rest of repair_tree(): repair only replaces inactive
                    // occurrences, and pruning happens afterwards.
                    segment_cache.emplace(
                        completed.edge,
                        CachedTreeSegment{completed.start, current});
                }
                if (!stack.empty() && !completed.cacheable) {
                    stack.back().cacheable = false;
                }
                continue;
            }

            const std::size_t child_offset = stack.back().next_child++;
            const std::size_t child_index =
                tree.direction == InvariantTreeDirection::Out
                    ? child_offset
                    : owner.replacement.size() - 1 - child_offset;
            const TheoremEdgeId edge_id = owner.replacement[child_index];
            ++stats.replacement_dag_arcs_examined;
            const TheoremEdgeRecord& edge = graph->edge(edge_id);

            if (!edge.active) {
                const auto cached = segment_cache.find(edge_id);
                if (cached != segment_cache.end() &&
                    cached->second.start == current &&
                    cached->second.terminal != old_child &&
                    tree.nodes[cached->second.start].live &&
                    tree.nodes[cached->second.terminal].live) {
                    if (!close_weight(current_distance,
                                      working_distance[current]) ||
                        current_signature !=
                            working_signature[current]) {
                        throw std::logic_error(
                            "replacement intersects a noncanonical tree "
                            "path");
                    }
                    current = cached->second.terminal;
                    // The cached segment was checked edge-for-edge against
                    // these exact tree distances.  Snapping to its terminal
                    // distance avoids changing floating-point association by
                    // replacing a long active-edge sum with owner.weight.
                    current_distance = working_distance[current];
                    current_signature = working_signature[current];
                    continue;
                }
                stack.push_back(
                    ExpansionFrame{edge_id, 0, current, true});
                continue;
            }

            if ((tree.direction == InvariantTreeDirection::Out &&
                 edge.from != tree.nodes[current].vertex) ||
                (tree.direction == InvariantTreeDirection::In &&
                 edge.to != tree.nodes[current].vertex)) {
                throw std::logic_error(
                    "replacement path has the wrong tree orientation");
            }
            const TheoremVertexId next_vertex =
                tree.direction == InvariantTreeDirection::Out ? edge.to
                                                              : edge.from;
            const double candidate_distance = checked_sum(
                current_distance, edge.weight,
                "replacement tree distance is outside double range");
            const CanonicalSignature candidate_signature =
                canonical_signature_add(current_signature,
                                        edge.canonical_signature);

            InvariantNodeId next = 0;
            const auto existing = tree.live_vertex.find(next_vertex);
            if (existing == tree.live_vertex.end()) {
                next = create_node(tree, next_vertex, stats);
                attach_new_parent(tree, current, next, edge_id);
                working_distance.resize(tree.nodes.size(),
                                        std::numeric_limits<double>::infinity());
                working_signature.resize(tree.nodes.size(),
                                         canonical_zero_signature());
                working_distance[next] = candidate_distance;
                working_signature[next] = candidate_signature;
            } else {
                next = existing->second;
                if (next == old_child) {
                    bool has_remaining_edge = false;
                    for (const ExpansionFrame& frame : stack) {
                        if (frame.next_child <
                            graph->edge(frame.edge).replacement.size()) {
                            has_remaining_edge = true;
                            break;
                        }
                    }
                    if (has_remaining_edge) {
                        throw std::logic_error(
                            "replacement path revisits its terminal node");
                    }
                    attach_new_parent(tree, current, next, edge_id);
                    stack.back().cacheable = false;
                } else if (!tree.nodes[next].parent.has_value()) {
                    throw std::logic_error(
                        "replacement path revisits the tree root");
                } else {
                    // Under the canonical-path premise, an already-present
                    // internal vertex can only be reached along the exact
                    // tree occurrence already stored for it.  Checking that
                    // occurrence is O(1); walking ancestors here for every
                    // edge makes a length-L shared prefix cost Theta(L^2).
                    if (!close_weight(candidate_distance,
                                      working_distance[next]) ||
                        candidate_signature != working_signature[next]) {
                        throw std::logic_error(
                            "replacement intersects a noncanonical tree "
                            "path");
                    }
                    // Reuse the existing occurrence instead of installing a
                    // second occurrence of next_vertex.
                }
            }
            current = next;
            current_distance = candidate_distance;
            current_signature = candidate_signature;
        }

        if (current != old_child) {
            throw std::logic_error(
                "replacement splice did not reach the old child");
        }
        if (!close_weight(current_distance, working_distance[old_child])) {
            throw std::logic_error(
                "replacement splice changed a maintained path distance");
        }
        if (current_signature != working_signature[old_child]) {
            throw std::logic_error(
                "replacement splice changed a maintained canonical path");
        }
        ++stats.repaired_occurrences;
    }

    void repair_tree(Tree& tree, MaintainInvariantStats& stats) {
        // Equal-weight replacements never change an existing root distance,
        // so one distance pass suffices for the entire repair batch.  Newly
        // materialized vertices receive their distance while being spliced.
        std::vector<double> working_distance = distances(tree);
        std::vector<CanonicalSignature> working_signature =
            canonical_signatures(tree);
        std::vector<PendingRepair> repairs;
        repairs.reserve(tree.live_vertex.size());
        const std::size_t original_node_count = tree.nodes.size();
        for (InvariantNodeId node = 0; node < original_node_count; ++node) {
            if (!tree.nodes[node].live ||
                !tree.nodes[node].parent_occurrence.has_value()) {
                continue;
            }
            const TheoremEdgeId edge_id = parent_edge(tree, node);
            if (graph->edge(edge_id).active ||
                stable_negative_macros.count(edge_id) != 0U) {
                continue;
            }
            repairs.push_back(PendingRepair{node, edge_id});
        }

        validate_replacement_closure(repairs, stats);

        // The cache stores O(1) tree endpoints, never flattened vectors.  On
        // a cache miss the DAG is streamed in path order.  Once a macro has
        // been shown to coincide with an active tree segment, every later
        // logical root that shares it jumps over the whole segment in O(1).
        // A macro ending at the occurrence currently being repaired is not
        // cached; after that occurrence is repaired, a later traversal can
        // certify and cache it.  Consequently each reachable certificate is
        // streamed at most twice in a successful batch (once as its own root
        // and once as a reusable segment), while every cache hit is charged
        // to one explicit replacement-DAG arc.
        TreeSegmentCache segment_cache;
        segment_cache.reserve(repairs.size());
        for (const PendingRepair& repair : repairs) {
            splice_occurrence(tree, repair.child, repair.edge,
                              working_distance, working_signature,
                              segment_cache, stats);
        }
    }

    void collect_descendants(const Tree& tree, InvariantNodeId root,
                             std::vector<InvariantNodeId>& result) const {
        std::vector<TreeTraversalFrame> stack;
        stack.push_back(TreeTraversalFrame{root, 0});
        while (!stack.empty()) {
            TreeTraversalFrame& frame = stack.back();
            if (frame.next_child ==
                tree.nodes[frame.node].children.size()) {
                stack.pop_back();
                continue;
            }
            const InvariantNodeId child =
                tree.nodes[frame.node].children[frame.next_child++];
            result.push_back(child);
            stack.push_back(TreeTraversalFrame{child, 0});
        }
    }

    TheoremEdgeId ensure_frontier_shortcut(Tree& tree,
                                           InvariantNodeId frontier,
                                           double frontier_distance,
                                           const CanonicalSignature&
                                               frontier_signature,
                                           MaintainInvariantStats& stats) {
        Node& node = tree.nodes[frontier];
        const double expected =
            tree.direction == InvariantTreeDirection::Out
                ? checked_sum(frontier_distance, tree.delta,
                              "out-shortcut weight overflow")
                : checked_sum(frontier_distance, -tree.delta,
                              "in-shortcut weight overflow");
        if (expected < 0.0) {
            throw std::logic_error(
                "prune frontier would create a negative shortcut");
        }

        if (node.boundary_shortcut.has_value()) {
            const TheoremEdgeRecord& existing =
                graph->edge(*node.boundary_shortcut);
            if (!existing.active ||
                !close_weight(existing.weight, expected) ||
                existing.canonical_signature != frontier_signature) {
                throw std::logic_error(
                    "frontier's existing boundary shortcut is stale");
            }
            return existing.id;
        }

        TheoremEdgeSpec spec;
        spec.from = tree.direction == InvariantTreeDirection::Out
                        ? tree.steiner
                        : node.vertex;
        spec.to = tree.direction == InvariantTreeDirection::Out
                      ? node.vertex
                      : tree.steiner;
        spec.weight = expected == 0.0 ? 0.0 : expected;
        // Role is path-local.  A different auxiliary branch in the same tree
        // must not demote this frontier's all-objective path.
        spec.role = frontier_signature.objective_defect == CanonicalValue{}
                        ? TheoremEdgeRole::Real
                        : TheoremEdgeRole::Auxiliary;
        spec.visibility = default_visibility(spec.role);
        spec.negative_hop = NegativeHopClass::Nonnegative;
        spec.canonical_signature = frontier_signature;
        const TheoremEdgeId edge = graph->add_edge(std::move(spec));
        ensure_reverse_size();
        node.boundary_shortcut = edge;
        boundary_owner.emplace(edge, std::make_pair(tree.id, frontier));
        ++stats.created_boundary_edges;
        return edge;
    }

    void plan_boundary_retirement(
        Tree& tree, InvariantNodeId terminal,
        TheoremEdgeId frontier_shortcut, TheoremEdgeId suffix_macro,
        std::vector<TheoremEdgeReplacementRequest>& requests) {
        Node& terminal_node = tree.nodes[terminal];
        if (!terminal_node.boundary_shortcut.has_value()) {
            return;
        }
        const TheoremEdgeId old = *terminal_node.boundary_shortcut;
        if (old == frontier_shortcut) {
            return;
        }
        if (!graph->edge(old).active) {
            throw std::logic_error(
                "owned boundary shortcut was retired externally");
        }

        std::vector<TheoremEdgeId> replacement;
        replacement.reserve(2);
        if (tree.direction == InvariantTreeDirection::Out) {
            replacement.push_back(frontier_shortcut);
            replacement.push_back(suffix_macro);
        } else {
            replacement.push_back(suffix_macro);
            replacement.push_back(frontier_shortcut);
        }
        requests.push_back(
            TheoremEdgeReplacementRequest{old, std::move(replacement)});
    }

    void kill_subtree(Tree& tree, InvariantNodeId node,
                      MaintainInvariantStats& stats) {
        std::vector<TreeTraversalFrame> stack;
        stack.push_back(TreeTraversalFrame{node, 0});
        while (!stack.empty()) {
            TreeTraversalFrame& frame = stack.back();
            if (frame.next_child <
                tree.nodes[frame.node].children.size()) {
                const InvariantNodeId child =
                    tree.nodes[frame.node].children[frame.next_child++];
                stack.push_back(TreeTraversalFrame{child, 0});
                continue;
            }

            const InvariantNodeId current = frame.node;
            stack.pop_back();
            if (tree.nodes[current].boundary_shortcut.has_value()) {
                throw std::logic_error(
                    "pruned node retained an unretired boundary shortcut");
            }
            if (tree.nodes[current].parent_occurrence.has_value()) {
                retire_occurrence(
                    *tree.nodes[current].parent_occurrence);
            }
            tree.live_vertex.erase(tree.nodes[current].vertex);
            tree.nodes[current].children.clear();
            tree.nodes[current].parent.reset();
            tree.nodes[current].position_in_parent.reset();
            tree.nodes[current].parent_occurrence.reset();
            tree.nodes[current].live = false;
            ++stats.pruned_tree_nodes;
        }
    }

    void prune_at(Tree& tree, InvariantNodeId frontier,
                  double frontier_distance,
                  const CanonicalSignature& frontier_signature,
                  MaintainInvariantStats& stats) {
        const TheoremEdgeId shortcut = ensure_frontier_shortcut(
            tree, frontier, frontier_distance, frontier_signature, stats);
        std::vector<InvariantNodeId> descendants;
        collect_descendants(tree, frontier, descendants);
        std::vector<TheoremEdgeReplacementRequest> retirements;
        std::vector<std::pair<InvariantNodeId, TheoremEdgeId>> commits;
        std::vector<InvariantNodeId> boundary_terminals;
        for (const InvariantNodeId node : descendants) {
            if (!tree.nodes[node].boundary_shortcut.has_value()) {
                continue;
            }
            const TheoremEdgeId old =
                *tree.nodes[node].boundary_shortcut;
            commits.emplace_back(node, old);
            boundary_terminals.push_back(node);
        }

        // Build one shared frontier-to-node certificate per pruned node when
        // the subtree owns any retiring boundary.  Each macro has constant
        // fan-in, so a long common trunk is stored once instead of being
        // copied into every leaf's replacement vector.
        if (!boundary_terminals.empty()) {
            std::unordered_map<InvariantNodeId, TheoremEdgeId> suffix_macro;
            suffix_macro.reserve(descendants.size());
            for (const InvariantNodeId node : descendants) {
                if (!tree.nodes[node].parent.has_value()) {
                    throw std::logic_error(
                        "pruned certificate node has no parent");
                }
                const InvariantNodeId parent = *tree.nodes[node].parent;
                const TheoremEdgeId tree_edge = parent_edge(tree, node);
                const TheoremEdgeRecord& edge = graph->edge(tree_edge);
                if (!edge.active || edge.is_negative_hop() ||
                    stable_negative_macros.count(tree_edge) != 0U) {
                    throw std::logic_error(
                        "a pruned shortcut suffix is not an active "
                        "nonnegative path");
                }

                std::vector<TheoremEdgeId> replacement;
                double weight = edge.weight;
                if (parent == frontier) {
                    replacement.push_back(tree_edge);
                } else {
                    const auto parent_macro = suffix_macro.find(parent);
                    if (parent_macro == suffix_macro.end()) {
                        throw std::logic_error(
                            "pruned certificate order lost its parent");
                    }
                    weight = checked_sum(
                        graph->edge(parent_macro->second).weight,
                        edge.weight,
                        "pruned path-certificate weight overflow");
                    if (tree.direction == InvariantTreeDirection::Out) {
                        replacement = {parent_macro->second, tree_edge};
                    } else {
                        replacement = {tree_edge, parent_macro->second};
                    }
                }

                TheoremEdgeSpec spec;
                spec.from = tree.direction == InvariantTreeDirection::Out
                                ? tree.nodes[frontier].vertex
                                : tree.nodes[node].vertex;
                spec.to = tree.direction == InvariantTreeDirection::Out
                              ? tree.nodes[node].vertex
                              : tree.nodes[frontier].vertex;
                spec.weight = weight == 0.0 ? 0.0 : weight;
                spec.role = TheoremEdgeRole::Auxiliary;
                spec.visibility = TheoremEdgeVisibility::Potential;
                spec.negative_hop = NegativeHopClass::Nonnegative;
                spec.canonical_signature =
                    graph->canonical_signature_of_path(replacement);
                const TheoremEdgeId macro =
                    graph->add_edge(std::move(spec));
                suffix_macro.emplace(node, macro);
                retirements.push_back(
                    TheoremEdgeReplacementRequest{
                        macro, std::move(replacement)});
            }
            for (const InvariantNodeId terminal : boundary_terminals) {
                plan_boundary_retirement(
                    tree, terminal, shortcut, suffix_macro.at(terminal),
                    retirements);
            }
        }
        graph->replace_edges_batch(std::move(retirements));
        for (const auto& [terminal, old] : commits) {
            tree.nodes[terminal].boundary_shortcut.reset();
            boundary_owner.erase(old);
        }
        stats.retired_boundary_edges += commits.size();

        const std::vector<InvariantNodeId> children =
            tree.nodes[frontier].children;
        tree.nodes[frontier].children.clear();
        for (const InvariantNodeId child : children) {
            kill_subtree(tree, child, stats);
        }
    }

    void prune_tree(Tree& tree, MaintainInvariantStats& stats) {
        const std::vector<double> distance = distances(tree);
        const std::vector<CanonicalSignature> signature =
            canonical_signatures(tree);
        const InvariantNodeId root = tree.live_vertex.at(tree.root);
        std::vector<InvariantNodeId> stack;
        stack.reserve(tree.live_vertex.size());
        stack.push_back(root);
        while (!stack.empty()) {
            const InvariantNodeId node = stack.back();
            stack.pop_back();
            if (!tree.nodes[node].live) {
                continue;
            }
            const bool exempt =
                node == root ||
                (tree.direction == InvariantTreeDirection::Out &&
                 tree.negative_head.has_value() &&
                 tree.nodes[node].vertex == *tree.negative_head);
            const bool internal = !tree.nodes[node].children.empty();
            const bool violates =
                tree.direction == InvariantTreeDirection::Out
                    ? distance[node] >= -tree.delta
                    : distance[node] >= tree.delta;
            if (!exempt && internal && violates) {
                prune_at(tree, node, distance[node], signature[node], stats);
                continue;
            }

            const std::vector<InvariantNodeId>& children =
                tree.nodes[node].children;
            for (auto child = children.rbegin(); child != children.rend();
                 ++child) {
                stack.push_back(*child);
            }
        }
    }

    [[nodiscard]] MaintainInvariantStats maintain() {
        MaintainInvariantStats stats;
        std::vector<InvariantTreeId> order(trees.size());
        for (InvariantTreeId id = 0; id < trees.size(); ++id) {
            order[id] = id;
        }
        std::stable_sort(order.begin(), order.end(), [&](InvariantTreeId a,
                                                          InvariantTreeId b) {
            return trees[a].level < trees[b].level;
        });

        for (const InvariantTreeId id : order) {
            repair_tree(trees[id], stats);
            prune_tree(trees[id], stats);
        }
        if (validate_after_mutation) {
            validate_or_throw();
        }
        return stats;
    }

    InvariantTreeId insert_tree(InvariantTreeSpec spec) {
        if (!std::isfinite(spec.delta)) {
            throw std::invalid_argument("tree Delta must be finite");
        }
        const TheoremVertexRecord& root_vertex = graph->vertex(spec.root);
        const TheoremVertexRecord& steiner_vertex = graph->vertex(spec.steiner);
        if (spec.level == 0 || steiner_vertex.steiner_level != spec.level ||
            root_vertex.steiner_level >= spec.level) {
            throw std::invalid_argument(
                "maintained tree has inconsistent Steiner levels");
        }
        if (spec.direction == InvariantTreeDirection::In &&
            spec.negative_head.has_value()) {
            throw std::invalid_argument(
                "an incoming tree cannot have a negative-head exception");
        }
        register_stable_macros(spec.stable_negative_macros);

        const InvariantTreeId id = trees.size();
        Tree tree;
        tree.id = id;
        tree.direction = spec.direction;
        tree.level = spec.level;
        tree.root = spec.root;
        tree.steiner = spec.steiner;
        tree.delta = spec.delta;
        tree.negative_head = spec.negative_head;
        tree.shortcut_role = spec.shortcut_role;
        tree.shortcut_visibility = spec.shortcut_visibility;
        tree.nodes.push_back(Node{0, spec.root, true, std::nullopt,
                                  std::nullopt, std::nullopt, {},
                                  std::nullopt});
        tree.live_vertex.emplace(spec.root, 0);
        trees.push_back(std::move(tree));

        struct PendingTreeArc {
            TheoremEdgeId edge = 0;
            TheoremVertexId child = 0;
        };
        std::unordered_map<TheoremVertexId, std::vector<PendingTreeArc>>
            arcs_from_parent;
        arcs_from_parent.reserve(spec.tree_edges.size());
        for (const TheoremEdgeId edge_id : spec.tree_edges) {
            const TheoremEdgeRecord& edge = graph->edge(edge_id);
            if (!edge.active &&
                stable_negative_macros.count(edge_id) == 0U) {
                throw std::invalid_argument(
                    "initial tree contains a replaceable inactive edge");
            }
            const TheoremVertexId parent_vertex =
                spec.direction == InvariantTreeDirection::Out ? edge.from
                                                             : edge.to;
            const TheoremVertexId child_vertex =
                spec.direction == InvariantTreeDirection::Out ? edge.to
                                                             : edge.from;
            arcs_from_parent[parent_vertex].push_back(
                PendingTreeArc{edge_id, child_vertex});
        }

        std::queue<TheoremVertexId> frontier;
        frontier.push(spec.root);
        std::size_t consumed = 0;
        while (!frontier.empty()) {
            const TheoremVertexId parent_vertex = frontier.front();
            frontier.pop();
            const auto found_arcs = arcs_from_parent.find(parent_vertex);
            if (found_arcs == arcs_from_parent.end()) {
                continue;
            }
            const InvariantNodeId parent =
                trees[id].live_vertex.at(parent_vertex);
            for (const PendingTreeArc& arc : found_arcs->second) {
                if (trees[id].live_vertex.count(arc.child) != 0U) {
                    throw std::invalid_argument(
                        "initial tree is cyclic or gives a vertex two "
                        "parents");
                }
                if (graph->vertex(arc.child).steiner_level >= spec.level) {
                    throw std::invalid_argument(
                        "initial tree leaves S_<level");
                }
                const InvariantNodeId child = trees[id].nodes.size();
                trees[id].nodes.push_back(Node{
                    child, arc.child, true, std::nullopt, std::nullopt,
                    std::nullopt, {}, std::nullopt});
                trees[id].live_vertex.emplace(arc.child, child);
                attach_new_parent(trees[id], parent, child, arc.edge);
                frontier.push(arc.child);
                ++consumed;
            }
        }
        if (consumed != spec.tree_edges.size()) {
            throw std::invalid_argument(
                "initial tree edge list is disconnected from its root");
        }

        const std::vector<double> initial_distance = distances(trees[id]);
        const std::vector<CanonicalSignature> initial_signature =
            canonical_signatures(trees[id]);
        for (const InvariantBoundarySpec& boundary :
             spec.boundary_shortcuts) {
            auto node = trees[id].live_vertex.find(boundary.leaf);
            if (node == trees[id].live_vertex.end() ||
                !trees[id].nodes[node->second].children.empty()) {
                throw std::invalid_argument(
                    "an initial boundary shortcut is not attached to a "
                    "tree leaf");
            }
            const TheoremEdgeRecord& edge = graph->edge(boundary.shortcut);
            const bool endpoints_ok =
                spec.direction == InvariantTreeDirection::Out
                    ? edge.from == spec.steiner && edge.to == boundary.leaf
                    : edge.from == boundary.leaf && edge.to == spec.steiner;
            const double expected =
                spec.direction == InvariantTreeDirection::Out
                    ? initial_distance[node->second] + spec.delta
                    : initial_distance[node->second] - spec.delta;
            if (!edge.active || !endpoints_ok || edge.weight < 0.0 ||
                edge.is_negative_hop() ||
                !close_weight(edge.weight, expected) ||
                edge.canonical_signature !=
                    initial_signature[node->second]) {
                throw std::invalid_argument(
                    "initial boundary shortcut has invalid endpoints, "
                    "weight, hop class, or canonical signature");
            }
            if (boundary_owner.count(boundary.shortcut) != 0U) {
                throw std::invalid_argument(
                    "a boundary shortcut is owned by two trees");
            }
            trees[id].nodes[node->second].boundary_shortcut =
                boundary.shortcut;
            boundary_owner.emplace(boundary.shortcut,
                                   std::make_pair(id, node->second));
        }

        if (validate_after_mutation) {
            validate_or_throw();
        }
        return id;
    }

    void register_stable_macros(
        const std::vector<TheoremEdgeId>& requested) {
        std::vector<TheoremEdgeId> roots;
        roots.reserve(requested.size());
        for (const TheoremEdgeId edge_id : requested) {
            // Snapshot/import paths commonly mention the same root macro in
            // several trees.  Its certificate was checked at first
            // registration, so resolving it again can only repeat work.
            if (stable_negative_macros.count(edge_id) != 0U) {
                continue;
            }
            const TheoremEdgeRecord& edge = graph->edge(edge_id);
            if (!edge.is_negative_hop() && !(edge.weight < 0.0)) {
                throw std::invalid_argument(
                    "stable macro was not a negative logical edge");
            }
            roots.push_back(edge_id);
        }

        // Count active negative hops over the union DAG, saturating at two.
        // A still-negative logical root requires exactly one; a neutralized
        // historical root may have zero.  Unlike flattening each root with
        // resolve_to_active_edges(), this takes O(V_DAG + E_DAG) traversal
        // time even when many roots share a deep replacement suffix.
        // Epoch-stamped graph-sized arrays are retained across calls; the live
        // DFS stack is only O(DAG depth).
        struct Frame {
            TheoremEdgeId edge = 0;
            std::size_t next_child = 0;
            std::uint8_t negative_hops = 0;
        };
        if (roots.empty()) {
            return;
        }
        const std::uint64_t epoch = begin_replacement_scratch();
        std::vector<Frame> stack;

        auto add_hops = [](std::uint8_t left,
                           std::uint8_t right) noexcept {
            return static_cast<std::uint8_t>(
                std::min<unsigned int>(2U, left + right));
        };
        auto enter = [&](TheoremEdgeId edge_id) {
            if (edge_id >= graph->edge_count()) {
                throw std::logic_error(
                    "replacement references a nonexistent edge");
            }
            const TheoremEdgeRecord& edge = graph->edge(edge_id);
            if (edge.active) {
                replacement_scratch_count[edge_id] =
                    edge.is_negative_hop() ? 1U : 0U;
                set_replacement_state(edge_id, epoch, 2U);
                return;
            }
            if (edge.replacement.empty()) {
                throw std::logic_error(
                    "inactive edge has no replacement path");
            }
            set_replacement_state(edge_id, epoch, 1U);
            stack.push_back(Frame{edge_id, 0, 0});
        };

        for (const TheoremEdgeId root : roots) {
            if (graph->edge(root).active) {
                continue;
            }
            if (replacement_state(root, epoch) == 0U) {
                enter(root);
                while (!stack.empty()) {
                    Frame& frame = stack.back();
                    const TheoremEdgeRecord& edge = graph->edge(frame.edge);
                    if (frame.next_child == edge.replacement.size()) {
                        const std::uint8_t count = frame.negative_hops;
                        const TheoremEdgeId completed = frame.edge;
                        stack.pop_back();
                        replacement_scratch_count[completed] = count;
                        set_replacement_state(completed, epoch, 2U);
                        if (!stack.empty()) {
                            stack.back().negative_hops = add_hops(
                                stack.back().negative_hops, count);
                        }
                        continue;
                    }

                    const TheoremEdgeId child =
                        edge.replacement[frame.next_child++];
                    if (child >= graph->edge_count()) {
                        throw std::logic_error(
                            "replacement references a nonexistent edge");
                    }
                    if (replacement_state(child, epoch) == 1U) {
                        throw std::logic_error(
                            "replacement dependency cycle detected");
                    }
                    if (replacement_state(child, epoch) == 2U) {
                        frame.negative_hops = add_hops(
                            frame.negative_hops,
                            replacement_scratch_count[child]);
                        continue;
                    }
                    enter(child);
                    if (replacement_state(child, epoch) == 2U) {
                        // Active children complete without pushing a frame.
                        stack.back().negative_hops = add_hops(
                            stack.back().negative_hops,
                            replacement_scratch_count[child]);
                    }
                }
            }
            const std::uint8_t negative_hops =
                replacement_scratch_count[root];
            // A historical root macro can be neutralized by a completed
            // reweighting round.  After hop classes are refreshed, its
            // equal-weight replacement then contains no current negative
            // hop, while the maintained tree still retains the logical root
            // atomically.  This is valid exactly when the logical macro is
            // itself nonnegative.  A still-negative logical macro must retain
            // one negative hop, and no stable macro may expand to two.
            if (negative_hops > 1U ||
                (negative_hops == 0U && graph->edge(root).weight < 0.0)) {
                throw std::invalid_argument(
                    "stable macro has an invalid negative-hop closure");
            }
        }

        stable_negative_macros.insert(roots.begin(), roots.end());
    }

    void register_stable_macro(TheoremEdgeId edge_id) {
        register_stable_macros({edge_id});
    }

    void validate_or_throw() const {
        std::vector<std::size_t> reverse_count(occurrences.size(), 0);
        for (TheoremEdgeId edge = 0; edge < reverse_users.size(); ++edge) {
            for (const InvariantOccurrenceId occurrence :
                 reverse_users[edge]) {
                if (occurrence >= occurrences.size() ||
                    occurrences[occurrence].edge != edge) {
                    throw std::logic_error(
                        "reverse tree-edge dependency index is malformed");
                }
                ++reverse_count[occurrence];
            }
        }
        for (const Occurrence& occurrence : occurrences) {
            if (reverse_count[occurrence.id] != 1) {
                throw std::logic_error(
                    "tree occurrence is missing or duplicated in reverse "
                    "dependencies");
            }
            if (!occurrence.live) {
                continue;
            }
            if (occurrence.tree >= trees.size() ||
                occurrence.child >= trees[occurrence.tree].nodes.size() ||
                !trees[occurrence.tree].nodes[occurrence.child].live ||
                trees[occurrence.tree].nodes[occurrence.child]
                        .parent_occurrence != occurrence.id) {
                throw std::logic_error("live tree occurrence is dangling");
            }
        }

        for (const Tree& tree : trees) {
            if (tree.live_vertex.count(tree.root) != 1U) {
                throw std::logic_error("tree root is absent");
            }
            const std::vector<double> distance = distances(tree);
            const std::vector<CanonicalSignature> signature =
                canonical_signatures(tree);
            const InvariantNodeId root = tree.live_vertex.at(tree.root);
            if (tree.nodes[root].parent.has_value() ||
                tree.nodes[root].position_in_parent.has_value()) {
                throw std::logic_error("tree root unexpectedly has a parent");
            }
            std::size_t reached = 0;
            auto validate_node = [&](InvariantNodeId node) {
                ++reached;
                const Node& record = tree.nodes[node];
                if (graph->vertex(record.vertex).steiner_level >=
                    tree.level) {
                    throw std::logic_error(
                        "tree contains a vertex outside S_<level");
                }
                const bool exempt =
                    node == root ||
                    (tree.direction == InvariantTreeDirection::Out &&
                     tree.negative_head.has_value() &&
                     record.vertex == *tree.negative_head);
                if (!exempt && !record.children.empty()) {
                    const bool inside =
                        tree.direction == InvariantTreeDirection::Out
                            ? distance[node] < -tree.delta
                            : distance[node] < tree.delta;
                    if (!inside) {
                        throw std::logic_error(
                            "internal tree node violates the strict Delta "
                            "threshold");
                    }
                }
            };

            validate_node(root);
            std::vector<TreeTraversalFrame> stack;
            stack.reserve(tree.live_vertex.size());
            stack.push_back(TreeTraversalFrame{root, 0});
            while (!stack.empty()) {
                TreeTraversalFrame& frame = stack.back();
                const InvariantNodeId parent = frame.node;
                const Node& parent_node = tree.nodes[parent];
                if (frame.next_child == parent_node.children.size()) {
                    stack.pop_back();
                    continue;
                }

                const std::size_t child_position = frame.next_child++;
                const InvariantNodeId child =
                    parent_node.children[child_position];
                const Node& child_node = tree.nodes[child];
                if (!child_node.live || child_node.parent != parent ||
                    child_node.position_in_parent != child_position) {
                    throw std::logic_error(
                        "tree parent/child relation is malformed");
                }
                const TheoremEdgeId edge_id = parent_edge(tree, child);
                const TheoremEdgeRecord& edge = graph->edge(edge_id);
                const bool endpoints_ok =
                    tree.direction == InvariantTreeDirection::Out
                        ? edge.from == parent_node.vertex &&
                              edge.to == child_node.vertex
                        : edge.from == child_node.vertex &&
                              edge.to == parent_node.vertex;
                if (!endpoints_ok) {
                    throw std::logic_error(
                        "tree edge has the wrong orientation");
                }
                if (!edge.active &&
                    stable_negative_macros.count(edge_id) == 0U) {
                    throw std::logic_error(
                        "tree retains a replaceable inactive edge");
                }
                if (stable_negative_macros.count(edge_id) != 0U) {
                    if (tree.direction != InvariantTreeDirection::Out ||
                        parent != root ||
                        !tree.negative_head.has_value() ||
                        child_node.vertex != *tree.negative_head) {
                        throw std::logic_error(
                            "stable negative macro is not the out-tree "
                            "root arc");
                    }
                } else if (edge.is_negative_hop()) {
                    throw std::logic_error(
                        "non-macro maintained-tree edge consumes a "
                        "negative hop");
                }
                validate_node(child);
                stack.push_back(TreeTraversalFrame{child, 0});
            }
            if (reached != tree.live_vertex.size()) {
                throw std::logic_error(
                    "tree vertex index contains a disconnected node");
            }

            for (const auto& [vertex, node_id] : tree.live_vertex) {
                const Node& node = tree.nodes[node_id];
                if (!node.live || node.vertex != vertex) {
                    throw std::logic_error(
                        "tree live-vertex index is inconsistent");
                }
                if (!node.boundary_shortcut.has_value()) {
                    continue;
                }
                const TheoremEdgeRecord& shortcut =
                    graph->edge(*node.boundary_shortcut);
                const bool endpoints_ok =
                    tree.direction == InvariantTreeDirection::Out
                        ? shortcut.from == tree.steiner &&
                              shortcut.to == vertex
                        : shortcut.from == vertex &&
                              shortcut.to == tree.steiner;
                const double expected =
                    tree.direction == InvariantTreeDirection::Out
                        ? distance[node_id] + tree.delta
                        : distance[node_id] - tree.delta;
                if (!shortcut.active || !endpoints_ok ||
                    shortcut.is_negative_hop() || shortcut.weight < 0.0 ||
                    !close_weight(shortcut.weight, expected) ||
                    shortcut.canonical_signature != signature[node_id]) {
                    throw std::logic_error(
                        "owned boundary shortcut is inconsistent with its "
                        "tree path");
                }
            }
        }
    }
};

MaintainInvariant::MaintainInvariant(TheoremGraph& graph,
                                     bool validate_after_mutation)
    : impl_(std::make_unique<Impl>(graph, validate_after_mutation)) {}

MaintainInvariant::~MaintainInvariant() = default;
MaintainInvariant::MaintainInvariant(MaintainInvariant&&) noexcept = default;
MaintainInvariant& MaintainInvariant::operator=(MaintainInvariant&&) noexcept =
    default;

InvariantTreeId MaintainInvariant::insert_tree(InvariantTreeSpec spec) {
    return impl_->insert_tree(std::move(spec));
}

void MaintainInvariant::register_stable_negative_macro(TheoremEdgeId edge) {
    impl_->register_stable_macro(edge);
}

void MaintainInvariant::register_stable_negative_macros(
    const std::vector<TheoremEdgeId>& edges) {
    impl_->register_stable_macros(edges);
}

MaintainInvariantStats MaintainInvariant::reweight_and_maintain(
    const std::vector<double>& potential) {
    if (potential.size() != impl_->graph->vertex_count()) {
        throw std::invalid_argument(
            "a reweighting potential must contain one value per vertex");
    }

    // Reject an invalid potential before mutating TheoremGraph.  The paper's
    // validity condition applies to every currently nonnegative potential-
    // visible edge, independent of its frozen hop class.
    for (const TheoremEdgeId edge_id :
         impl_->graph->active_edge_ids(TheoremGraphViewKind::Potential)) {
        const TheoremEdgeRecord& edge = impl_->graph->edge(edge_id);
        if (edge.weight < 0.0) {
            continue;
        }
        const long double candidate =
            static_cast<long double>(edge.weight) +
            static_cast<long double>(potential[edge.from]) -
            static_cast<long double>(potential[edge.to]);
        if (!(candidate >= 0.0L)) {
            throw std::invalid_argument(
                "MaintainInvariant received an invalid potential");
        }
    }

    std::vector<double> new_delta;
    new_delta.reserve(impl_->trees.size());
    for (const Impl::Tree& tree : impl_->trees) {
        const long double value =
            static_cast<long double>(tree.delta) +
            static_cast<long double>(potential[tree.steiner]) -
            static_cast<long double>(potential[tree.root]);
        const long double limit =
            static_cast<long double>(std::numeric_limits<double>::max());
        if (!std::isfinite(value) || value > limit || value < -limit) {
            throw std::overflow_error("updated tree Delta is not finite");
        }
        new_delta.push_back(static_cast<double>(value));
    }

    impl_->graph->reweight(potential);
    for (InvariantTreeId tree = 0; tree < impl_->trees.size(); ++tree) {
        impl_->trees[tree].delta = new_delta[tree];
    }
    try {
        return impl_->maintain();
    } catch (const std::logic_error& error) {
        throw InvariantReweightMaintenanceError(error.what());
    }
}

MaintainInvariantStats MaintainInvariant::maintain() {
    return impl_->maintain();
}

std::size_t MaintainInvariant::tree_count() const noexcept {
    return impl_->trees.size();
}

double MaintainInvariant::delta(InvariantTreeId tree) const {
    if (tree >= impl_->trees.size()) {
        throw std::out_of_range("maintained tree ID is out of range");
    }
    return impl_->trees[tree].delta;
}

bool MaintainInvariant::contains_vertex(InvariantTreeId tree,
                                        TheoremVertexId vertex) const {
    if (tree >= impl_->trees.size()) {
        throw std::out_of_range("maintained tree ID is out of range");
    }
    return impl_->trees[tree].live_vertex.count(vertex) != 0U;
}

std::optional<InvariantNodeView> MaintainInvariant::find_node(
    InvariantTreeId tree, TheoremVertexId vertex) const {
    if (tree >= impl_->trees.size()) {
        throw std::out_of_range("maintained tree ID is out of range");
    }
    const auto found = impl_->trees[tree].live_vertex.find(vertex);
    if (found == impl_->trees[tree].live_vertex.end()) {
        return std::nullopt;
    }
    const Impl::Node& node = impl_->trees[tree].nodes[found->second];
    std::optional<TheoremEdgeId> edge;
    if (node.parent_occurrence.has_value()) {
        edge = impl_->occurrences[*node.parent_occurrence].edge;
    }
    return InvariantNodeView{node.id, node.vertex, node.live, node.parent,
                             edge, node.boundary_shortcut};
}

std::vector<InvariantNodeView> MaintainInvariant::live_nodes(
    InvariantTreeId tree) const {
    if (tree >= impl_->trees.size()) {
        throw std::out_of_range("maintained tree ID is out of range");
    }
    std::vector<InvariantNodeView> result;
    result.reserve(impl_->trees[tree].live_vertex.size());
    for (const Impl::Node& node : impl_->trees[tree].nodes) {
        if (!node.live) {
            continue;
        }
        std::optional<TheoremEdgeId> edge;
        if (node.parent_occurrence.has_value()) {
            edge = impl_->occurrences[*node.parent_occurrence].edge;
        }
        result.push_back(InvariantNodeView{
            node.id, node.vertex, true, node.parent, edge,
            node.boundary_shortcut});
    }
    return result;
}

std::vector<InvariantTreeSpec> MaintainInvariant::snapshot_tree_specs()
    const {
    std::vector<InvariantTreeSpec> result;
    result.reserve(impl_->trees.size());
    for (const Impl::Tree& tree : impl_->trees) {
        InvariantTreeSpec spec;
        spec.direction = tree.direction;
        spec.level = tree.level;
        spec.root = tree.root;
        spec.steiner = tree.steiner;
        spec.delta = tree.delta;
        spec.negative_head = tree.negative_head;
        spec.shortcut_role = tree.shortcut_role;
        spec.shortcut_visibility = tree.shortcut_visibility;
        spec.tree_edges.reserve(
            tree.live_vertex.empty() ? 0 : tree.live_vertex.size() - 1);

        for (const auto& [vertex, node_id] : tree.live_vertex) {
            const Impl::Node& node = tree.nodes[node_id];
            if (!node.live || node.vertex != vertex) {
                throw std::logic_error(
                    "cannot snapshot an inconsistent live-vertex index");
            }
            if (node.parent_occurrence.has_value()) {
                const Impl::Occurrence& occurrence =
                    impl_->occurrences[*node.parent_occurrence];
                if (!occurrence.live || occurrence.tree != tree.id ||
                    occurrence.child != node.id) {
                    throw std::logic_error(
                        "cannot snapshot an inconsistent tree occurrence");
                }
                spec.tree_edges.push_back(occurrence.edge);
                if (impl_->stable_negative_macros.count(occurrence.edge) !=
                    0U) {
                    spec.stable_negative_macros.push_back(occurrence.edge);
                }
            }
            if (node.boundary_shortcut.has_value()) {
                spec.boundary_shortcuts.push_back(
                    InvariantBoundarySpec{node.vertex,
                                          *node.boundary_shortcut});
            }
        }
        result.push_back(std::move(spec));
    }
    return result;
}

std::vector<InvariantOccurrenceId> MaintainInvariant::edge_users(
    TheoremEdgeId edge) const {
    static_cast<void>(impl_->graph->edge(edge));
    std::vector<InvariantOccurrenceId> result;
    if (edge >= impl_->reverse_users.size()) {
        return result;
    }
    for (const InvariantOccurrenceId occurrence :
         impl_->reverse_users[edge]) {
        if (impl_->occurrences[occurrence].live) {
            result.push_back(occurrence);
        }
    }
    return result;
}

void MaintainInvariant::validate_or_throw() const {
    impl_->validate_or_throw();
}

}  // namespace albf
