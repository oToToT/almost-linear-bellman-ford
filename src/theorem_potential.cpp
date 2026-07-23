#include "albf/theorem_potential.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <queue>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>

namespace albf {
namespace {

void validate_tolerance(const TheoremPotentialTolerance& tolerance) {
    if (!std::isfinite(tolerance.absolute) || tolerance.absolute < 0.0 ||
        !std::isfinite(tolerance.relative) || tolerance.relative < 0.0) {
        throw std::invalid_argument(
            "theorem-potential tolerances must be finite and nonnegative");
    }
}

void increment_work_counter(std::size_t& counter, const char* message) {
    if (counter == std::numeric_limits<std::size_t>::max()) {
        throw std::overflow_error(message);
    }
    ++counter;
}

struct ChildConstruction {
    TheoremGraph graph;
    std::vector<TheoremVertexId> vertex_to_parent;
    std::vector<std::optional<TheoremEdgeId>> edge_to_parent;
    std::vector<InvariantTreeSpec> initial_forest;
    TheoremForestSignatureStats forest_signature_stats;
};

[[nodiscard]] std::size_t layered_copy_index(
    const BetweennessFixingGraph& layered, TheoremVertexId vertex) {
    const BetweennessVertexMapping& mapping =
        layered.vertex_mapping.at(vertex);
    switch (mapping.kind) {
        case BetweennessVertexKind::central:
            return 0;
        case BetweennessVertexKind::forward:
            return mapping.layer;
        case BetweennessVertexKind::backward:
            return layered.hop_bound + mapping.layer;
        case BetweennessVertexKind::sampled_tail:
        case BetweennessVertexKind::sampled_head:
            break;
    }
    throw std::logic_error(
        "a sampled connector vertex is not a G+ copy");
}

[[nodiscard]] TheoremVertexId copied_vertex(
    const BetweennessFixingGraph& layered, std::size_t copy,
    TheoremVertexId parent_vertex) {
    if (copy == 0) {
        return layered.central_copy.at(parent_vertex);
    }
    if (copy <= layered.hop_bound) {
        return layered.forward_copy.at(copy).at(parent_vertex);
    }
    const std::size_t backward_layer = copy - layered.hop_bound;
    return layered.backward_copy.at(backward_layer).at(parent_vertex);
}

[[nodiscard]] std::vector<TheoremEdgeId> map_edge_path(
    const std::vector<std::vector<std::optional<TheoremEdgeId>>>&
        same_copy_edge,
    const std::unordered_map<TheoremEdgeId, std::size_t>& parent_to_compact,
    std::size_t copy, const std::vector<TheoremEdgeId>& parent_path) {
    std::vector<TheoremEdgeId> result;
    result.reserve(parent_path.size());
    for (const TheoremEdgeId parent_edge : parent_path) {
        const auto position = parent_to_compact.find(parent_edge);
        if (position == parent_to_compact.end() ||
            !same_copy_edge[copy][position->second].has_value()) {
            throw std::logic_error(
                "a copied theorem path lost a parent edge");
        }
        result.push_back(*same_copy_edge[copy][position->second]);
    }
    return result;
}

class InvariantPathSignatureWorkspace {
public:
    struct Arc {
        TheoremVertexId child = 0;
        TheoremEdgeId edge = 0;
    };

    InvariantPathSignatureWorkspace(
        std::size_t vertex_count, TheoremForestSignatureStats& stats)
        : arcs_(vertex_count), signature_(vertex_count),
          signature_epoch_(vertex_count, 0U) {
        stats.dense_workspace_vertices = vertex_count;
    }

    void build(const TheoremGraph& graph, const InvariantTreeSpec& tree,
               TheoremForestSignatureStats& stats) {
        if (tree.root >= graph.vertex_count()) {
            throw std::logic_error(
                "a copied invariant tree root is outside the child graph");
        }
        increment_work_counter(
            stats.trees_reconstructed,
            "copied-forest tree work counter overflowed");
        begin_epoch();
        touched_parents_.clear();
        pending_.clear();

        for (const TheoremEdgeId edge_id : tree.tree_edges) {
            const TheoremEdgeRecord& edge = graph.edge(edge_id);
            const TheoremVertexId parent =
                tree.direction == InvariantTreeDirection::Out ? edge.from
                                                               : edge.to;
            const TheoremVertexId child =
                tree.direction == InvariantTreeDirection::Out ? edge.to
                                                               : edge.from;
            if (arcs_[parent].empty()) {
                touched_parents_.push_back(parent);
            }
            arcs_[parent].push_back(Arc{child, edge_id});
            increment_work_counter(
                stats.edge_occurrences_examined,
                "copied-forest signature work counter overflowed");
        }

        signature_epoch_[tree.root] = epoch_;
        signature_[tree.root] = canonical_zero_signature();
        pending_.push_back(tree.root);
        std::size_t next_pending = 0;
        std::size_t consumed = 0;
        std::size_t visited = 1;
        while (next_pending < pending_.size()) {
            const TheoremVertexId parent = pending_[next_pending++];
            const CanonicalSignature parent_signature = signature_[parent];
            for (const Arc& arc : arcs_[parent]) {
                increment_work_counter(
                    stats.edge_occurrences_examined,
                    "copied-forest signature work counter overflowed");
                if (signature_epoch_[arc.child] == epoch_) {
                    throw std::logic_error(
                        "a copied invariant tree is cyclic or has two parents");
                }
                signature_epoch_[arc.child] = epoch_;
                signature_[arc.child] = canonical_signature_add(
                    parent_signature,
                    graph.edge(arc.edge).canonical_signature);
                ++consumed;
                ++visited;
                pending_.push_back(arc.child);
            }
        }
        if (consumed != tree.tree_edges.size()) {
            throw std::logic_error(
                "a copied invariant tree is disconnected from its root");
        }
        stats.peak_tree_vertices =
            std::max(stats.peak_tree_vertices, visited);

        // Clear only buckets touched by this tree.  Their capacities remain
        // reusable; summed retained capacity is bounded by forest occurrences,
        // while the dense bucket/signature arrays were allocated only once.
        for (const TheoremVertexId parent : touched_parents_) {
            arcs_[parent].clear();
        }
    }

    [[nodiscard]] bool contains(TheoremVertexId vertex) const noexcept {
        return vertex < signature_epoch_.size() &&
               signature_epoch_[vertex] == epoch_;
    }

    [[nodiscard]] const CanonicalSignature& signature(
        TheoremVertexId vertex) const {
        if (!contains(vertex)) {
            throw std::logic_error(
                "a copied boundary leaf is absent from its tree");
        }
        return signature_[vertex];
    }

private:
    void begin_epoch() {
        ++epoch_;
        if (epoch_ == 0U) {
            std::fill(signature_epoch_.begin(), signature_epoch_.end(), 0U);
            epoch_ = 1U;
        }
    }

    std::vector<std::vector<Arc>> arcs_;
    std::vector<CanonicalSignature> signature_;
    std::vector<std::size_t> signature_epoch_;
    std::vector<TheoremVertexId> touched_parents_;
    std::vector<TheoremVertexId> pending_;
    std::size_t epoch_ = 0;
};

ChildConstruction build_child_graph(
    const TheoremGraph& parent,
    const MaterializedTheoremView& materialized,
    const BetweennessFixingGraph& layered,
    const std::vector<InvariantTreeSpec>& parent_forest,
    bool validate_structures) {
    if (layered.vertex_mapping.size() != layered.graph.vertex_count() ||
        layered.recursive_edge_to_layered_edge.size() !=
            layered.recursive_objective.edge_count()) {
        throw std::logic_error(
            "the Lemma 4.2 construction has inconsistent mappings");
    }
    if (materialized.graph.vertex_count() != parent.vertex_count()) {
        throw std::logic_error(
            "the materialized Search view changed stable vertex IDs");
    }

    TheoremGraph child(
        parent.canonical_seed() ^
            UINT64_C(0x9e3779b97f4a7c15),
        parent.runtime_proof_collision_shadow_enabled());
    child.reserve_vertices(layered.recursive_objective.vertex_count());
    child.reserve_edges(layered.recursive_objective.edge_count());
    child.advance_to_generation(parent.current_generation());

    std::vector<TheoremVertexId> vertex_to_parent;
    vertex_to_parent.reserve(layered.vertex_mapping.size());
    for (TheoremVertexId child_id = 0;
         child_id < layered.vertex_mapping.size(); ++child_id) {
        const Vertex mapped =
            layered.vertex_mapping[child_id].original_vertex;
        if (mapped >= parent.vertex_count()) {
            throw std::logic_error(
                "a layered vertex maps outside the parent graph");
        }

        TheoremVertexId inserted = 0;
        if (child_id < parent.vertex_count()) {
            if (mapped != child_id) {
                throw std::logic_error(
                    "a central layered vertex lost its stable parent ID");
            }
            const TheoremVertexRecord& parent_vertex =
                parent.vertex(child_id);
            if (parent_vertex.original_vertex == child_id) {
                inserted = child.add_vertex(parent_vertex.steiner_level);
            } else {
                if (parent_vertex.original_vertex >= child_id) {
                    throw std::logic_error(
                        "a parent copy precedes its canonical vertex");
                }
                inserted =
                    child.add_vertex_copy(parent_vertex.original_vertex);
            }
        } else {
            // Central child IDs are identical to parent IDs, so copying the
            // mapped central vertex preserves both the parent's canonical
            // identity and its Steiner level.
            inserted = child.add_vertex_copy(mapped);
        }
        if (inserted != child_id) {
            throw std::logic_error(
                "child theorem vertex IDs diverged from layered IDs");
        }
        vertex_to_parent.push_back(mapped);
    }

    std::vector<std::optional<TheoremEdgeId>> edge_to_parent;
    edge_to_parent.reserve(layered.recursive_objective.edge_count());
    std::vector<NegativeHopClass> desired_hop_class;
    desired_hop_class.reserve(layered.recursive_objective.edge_count());
    if (layered.forward_copy.size() >
        std::numeric_limits<std::size_t>::max() -
            layered.backward_copy.size()) {
        throw std::overflow_error(
            "the copied invariant forest has too many layers");
    }
    const std::size_t copy_count =
        layered.forward_copy.size() + layered.backward_copy.size() - 1;

    // A recursive copy only needs the live graph plus the replacement closure
    // of inactive logical records named by a live maintained tree.  Copying
    // every tombstone ever allocated would make Lemma 4.2 depend on historical
    // allocation rather than the current O(|E(G)|)-size instance.
    const std::vector<TheoremEdgeId> active_parent_ids =
        parent.active_record_ids();
    std::unordered_set<TheoremEdgeId> copied_parent_record;
    copied_parent_record.reserve(active_parent_ids.size());
    std::size_t replacement_closure_arcs = 0;
    std::queue<TheoremEdgeId> pending_parent_record;
    const auto include_parent_record = [&](TheoremEdgeId id) {
        if (id >= parent.edge_count()) {
            throw std::logic_error(
                "a maintained forest references a nonexistent parent edge");
        }
        if (copied_parent_record.insert(id).second) {
            pending_parent_record.push(id);
        }
    };
    for (const TheoremEdgeId id : active_parent_ids) {
        include_parent_record(id);
    }
    for (const InvariantTreeSpec& tree : parent_forest) {
        for (const TheoremEdgeId id : tree.tree_edges) {
            include_parent_record(id);
        }
        for (const TheoremEdgeId id : tree.stable_negative_macros) {
            include_parent_record(id);
        }
        for (const InvariantBoundarySpec& boundary :
             tree.boundary_shortcuts) {
            include_parent_record(boundary.shortcut);
        }
    }
    while (!pending_parent_record.empty()) {
        const TheoremEdgeId id = pending_parent_record.front();
        pending_parent_record.pop();
        for (const TheoremEdgeId replacement : parent.edge(id).replacement) {
            increment_work_counter(
                replacement_closure_arcs,
                "recursive live-closure arc counter overflowed");
            include_parent_record(replacement);
        }
    }

    std::vector<TheoremEdgeId> copied_parent_ids(
        copied_parent_record.begin(), copied_parent_record.end());
    std::sort(copied_parent_ids.begin(), copied_parent_ids.end());
    std::unordered_map<TheoremEdgeId, std::size_t> parent_to_compact;
    parent_to_compact.reserve(copied_parent_ids.size());
    for (std::size_t compact = 0;
         compact < copied_parent_ids.size(); ++compact) {
        parent_to_compact.emplace(copied_parent_ids[compact], compact);
    }

    std::vector<std::vector<std::optional<TheoremEdgeId>>>
        same_copy_edge(
            copy_count,
            std::vector<std::optional<TheoremEdgeId>>(
                copied_parent_ids.size()));
    for (EdgeId child_edge = 0;
         child_edge < layered.recursive_objective.edge_count();
         ++child_edge) {
        const EdgeId layered_edge =
            layered.recursive_edge_to_layered_edge[child_edge];
        if (layered_edge >= layered.graph.edge_count() ||
            layered_edge >= layered.edge_metadata.size()) {
            throw std::logic_error(
                "a recursive edge maps outside the layered graph");
        }
        const Edge& edge = layered.recursive_objective.edge(child_edge);
        const LayeredConstructedEdgeMetadata& edge_info =
            layered.edge_metadata[layered_edge];

        std::optional<TheoremEdgeId> parent_edge;
        if (edge_info.input_edge.has_value()) {
            parent_edge = theorem_edge_id(materialized,
                                          *edge_info.input_edge);
        }

        TheoremEdgeSpec spec;
        spec.from = edge.from;
        spec.to = edge.to;
        spec.weight = edge.weight;
        spec.role = TheoremEdgeRole::Real;
        spec.negative_hop =
            edge_info.frozen_negative ? NegativeHopClass::Negative
                                      : NegativeHopClass::Nonnegative;
        spec.generation = parent.current_generation();
        const bool represents_parent_edge =
            edge_info.origin == LayeredEdgeOrigin::copied_nonnegative ||
            edge_info.origin == LayeredEdgeOrigin::shifted_frozen ||
            edge_info.origin == LayeredEdgeOrigin::sampled_negative;
        CanonicalSignature child_signature = canonical_zero_signature();
        if (represents_parent_edge && parent_edge.has_value()) {
            child_signature = parent.edge(*parent_edge).canonical_signature;
            // Every recursive-objective record is Real in the child, even
            // when it was promoted from a parent Auxiliary constraint.
            child_signature.objective_defect = {};
        }
        spec.canonical_signature = child_signature;
        const TheoremEdgeId inserted = child.add_edge(std::move(spec));
        if (inserted != child_edge) {
            throw std::logic_error(
                "child theorem edge IDs diverged from recursive IDs");
        }
        desired_hop_class.push_back(
            edge_info.frozen_negative ? NegativeHopClass::Negative
                                      : NegativeHopClass::Nonnegative);

        edge_to_parent.push_back(parent_edge);

        if (parent_edge.has_value() &&
            edge_info.origin == LayeredEdgeOrigin::copied_nonnegative) {
            const std::size_t copy =
                layered_copy_index(layered, edge.from);
            const auto position = parent_to_compact.find(*parent_edge);
            if (position == parent_to_compact.end()) {
                throw std::logic_error(
                    "an active layered edge was omitted from child state");
            }
            const std::size_t compact = position->second;
            std::optional<TheoremEdgeId>& slot =
                same_copy_edge[copy][compact];
            if (slot.has_value()) {
                throw std::logic_error(
                    "a G+ copy contains a parent edge twice");
            }
            slot = inserted;
        }
    }


    // The recursive real objective above contains the shifted inter-layer
    // constraints and sampled negative connectors.  Lemma 4.2 additionally
    // requires every G+ layer to carry an independent copy of the parent's
    // maintenance state.  Add a same-layer auxiliary clone for every parent
    // record not already represented by a copied nonnegative constraint.
    // This includes frozen hops, Potential-only edges, and inactive
    // witness/replacement history.  None of these clones enters the child's
    // real objective.
    const TheoremEdgeVisibility copied_visibility =
        TheoremEdgeVisibility::Search |
        TheoremEdgeVisibility::Potential;

    // Recompute objective defects in the child role context.  Active records
    // already represented by a recursive Real edge have defect zero; active
    // shadow-only records are Auxiliary and have defect one.  An inactive
    // logical clone must equal the sum of its mapped replacement, so evaluate
    // the parent replacement DAG bottom-up before allocating those clones.
    std::vector<CanonicalValue> child_objective_defect(
        copied_parent_ids.size());
    std::vector<std::uint8_t> defect_state(copied_parent_ids.size(), 0U);
    struct DefectFrame {
        TheoremEdgeId edge = 0;
        std::size_t next_child = 0;
    };
    std::vector<DefectFrame> defect_stack;
    for (const TheoremEdgeId root : copied_parent_ids) {
        const std::size_t root_compact = parent_to_compact.at(root);
        if (defect_state[root_compact] == 2U) {
            continue;
        }
        defect_stack.push_back(DefectFrame{root, 0});
        while (!defect_stack.empty()) {
            DefectFrame& frame = defect_stack.back();
            const TheoremEdgeRecord& source = parent.edge(frame.edge);
            const std::size_t compact = parent_to_compact.at(frame.edge);
            if (source.active || source.replacement.empty()) {
                child_objective_defect[compact] =
                    source.active &&
                            same_copy_edge[0][compact].has_value()
                        ? CanonicalValue{}
                        : CanonicalValue{0, 1};
                defect_state[compact] = 2U;
                defect_stack.pop_back();
                continue;
            }
            if (defect_state[compact] == 0U) {
                defect_state[compact] = 1U;
            }
            if (frame.next_child < source.replacement.size()) {
                const TheoremEdgeId child =
                    source.replacement[frame.next_child++];
                const auto child_position = parent_to_compact.find(child);
                if (child_position == parent_to_compact.end()) {
                    throw std::logic_error(
                        "a copied replacement lost a child edge");
                }
                if (defect_state[child_position->second] == 1U) {
                    throw std::logic_error(
                        "a copied replacement contains a cycle");
                }
                if (defect_state[child_position->second] == 0U) {
                    defect_stack.push_back(DefectFrame{child, 0});
                }
                continue;
            }
            CanonicalValue sum;
            for (const TheoremEdgeId child : source.replacement) {
                const std::size_t child_compact =
                    parent_to_compact.at(child);
                sum = canonical_value_add(
                    sum, child_objective_defect[child_compact]);
            }
            child_objective_defect[compact] = sum;
            defect_state[compact] = 2U;
            defect_stack.pop_back();
        }
    }
    for (std::size_t copy = 0; copy < copy_count; ++copy) {
        for (std::size_t compact = 0;
             compact < copied_parent_ids.size(); ++compact) {
            if (same_copy_edge[copy][compact].has_value()) {
                continue;
            }
            const TheoremEdgeId parent_edge = copied_parent_ids[compact];
            const TheoremEdgeRecord& source = parent.edge(parent_edge);
            TheoremEdgeSpec spec;
            spec.from = copied_vertex(layered, copy, source.from);
            spec.to = copied_vertex(layered, copy, source.to);
            spec.weight = source.weight;
            spec.role = TheoremEdgeRole::Auxiliary;
            TheoremEdgeVisibility visibility =
                source.visibility & copied_visibility;
            if (visibility == TheoremEdgeVisibility::None) {
                // add_edge() requires a temporarily active record to belong
                // to at least one view.  Inactive history is retired only
                // after the complete copy-local DAG has been allocated.
                visibility = TheoremEdgeVisibility::Potential;
            }
            spec.visibility = visibility;
            spec.negative_hop = source.negative_hop;
            spec.generation = source.generation;
            CanonicalSignature signature = source.canonical_signature;
            signature.objective_defect = child_objective_defect[compact];
            spec.canonical_signature = signature;
            const TheoremEdgeId inserted = child.add_edge(std::move(spec));
            same_copy_edge[copy][compact] = inserted;
            edge_to_parent.push_back(parent_edge);
            desired_hop_class.push_back(source.negative_hop);
        }
    }

    // Recreate the replacement DAG needed by the live forest within every
    // independent copy after all stable target IDs exist.  Witness vectors are
    // proof/debug provenance and are not consumed by maintenance; omitting
    // them avoids dragging unrelated historical certificates into the child.
    // Batch retirement preserves dependencies between inactive logical edges
    // without depending on their input order.
    std::vector<TheoremEdgeReplacementRequest> retirements;
    std::vector<TheoremEdgeId> deletions;
    for (std::size_t copy = 0; copy < copy_count; ++copy) {
        for (std::size_t compact = 0;
             compact < copied_parent_ids.size(); ++compact) {
            const TheoremEdgeId parent_edge = copied_parent_ids[compact];
            const TheoremEdgeRecord& source = parent.edge(parent_edge);
            const TheoremEdgeId clone =
                *same_copy_edge[copy][compact];
            if (!source.active) {
                if (source.replacement.empty()) {
                    deletions.push_back(clone);
                } else {
                    retirements.push_back(TheoremEdgeReplacementRequest{
                        clone, map_edge_path(same_copy_edge,
                                             parent_to_compact, copy,
                                             source.replacement)});
                }
            }
        }
    }
    child.replace_edges_batch(std::move(retirements));
    for (const TheoremEdgeId deletion : deletions) {
        child.deactivate_edge(deletion);
    }

    std::vector<InvariantTreeSpec> child_forest;
    TheoremForestSignatureStats child_forest_signature_stats;
    child_forest_signature_stats.active_parent_records =
        active_parent_ids.size();
    child_forest_signature_stats.live_closure_records =
        copied_parent_ids.size();
    child_forest_signature_stats.replacement_closure_arcs =
        replacement_closure_arcs;
    InvariantPathSignatureWorkspace signature_workspace(
        child.vertex_count(), child_forest_signature_stats);
    if (copy_count != 0 &&
        parent_forest.size() >
            std::numeric_limits<std::size_t>::max() / copy_count) {
        throw std::overflow_error(
            "the copied invariant forest has too many trees");
    }
    child_forest.reserve(parent_forest.size() * copy_count);
    std::vector<std::size_t> forest_order(parent_forest.size());
    for (std::size_t index = 0; index < forest_order.size(); ++index) {
        forest_order[index] = index;
    }
    std::stable_sort(
        forest_order.begin(), forest_order.end(),
        [&](std::size_t left, std::size_t right) {
            return parent_forest[left].level < parent_forest[right].level;
        });
    for (std::size_t copy = 0; copy < copy_count; ++copy) {
        // A boundary shortcut is both owned by its lower-level tree and may be
        // a tree edge of a higher-level tree.  Its child-role defect must equal
        // the mapped owner path, so it cannot always reuse the promoted Real
        // recursive-objective copy.  Process levels bottom-up and route every
        // later forest occurrence through the path-local owner clone.
        std::unordered_map<TheoremEdgeId, TheoremEdgeId> boundary_override;
        const auto map_forest_path =
            [&](const std::vector<TheoremEdgeId>& parent_path) {
                std::vector<TheoremEdgeId> mapped;
                mapped.reserve(parent_path.size());
                for (const TheoremEdgeId parent_edge : parent_path) {
                    const auto override =
                        boundary_override.find(parent_edge);
                    if (override != boundary_override.end()) {
                        mapped.push_back(override->second);
                        continue;
                    }
                    const auto position =
                        parent_to_compact.find(parent_edge);
                    if (position == parent_to_compact.end()) {
                        throw std::logic_error(
                            "a copied forest path lost a same-copy edge");
                    }
                    const std::size_t compact = position->second;
                    if (!same_copy_edge[copy][compact].has_value()) {
                        throw std::logic_error(
                            "a copied forest path lost a same-copy edge");
                    }
                    mapped.push_back(*same_copy_edge[copy][compact]);
                }
                return mapped;
            };

        for (const std::size_t tree_index : forest_order) {
            const InvariantTreeSpec& parent_spec =
                parent_forest[tree_index];
            InvariantTreeSpec spec = parent_spec;
            spec.root = copied_vertex(layered, copy, parent_spec.root);
            spec.steiner = copied_vertex(layered, copy,
                                         parent_spec.steiner);
            if (parent_spec.negative_head.has_value()) {
                spec.negative_head = copied_vertex(
                    layered, copy, *parent_spec.negative_head);
            }
            spec.tree_edges = map_forest_path(parent_spec.tree_edges);
            spec.stable_negative_macros =
                map_forest_path(parent_spec.stable_negative_macros);
            signature_workspace.build(
                child, spec, child_forest_signature_stats);
            spec.boundary_shortcuts.clear();
            spec.boundary_shortcuts.reserve(
                parent_spec.boundary_shortcuts.size());
            for (const InvariantBoundarySpec& boundary :
                 parent_spec.boundary_shortcuts) {
                increment_work_counter(
                    child_forest_signature_stats.boundary_lookups,
                    "copied-forest boundary work counter overflowed");
                if (boundary.shortcut >= parent.edge_count() ||
                    boundary_override.count(boundary.shortcut) != 0U) {
                    throw std::logic_error(
                        "a copied boundary shortcut has multiple owners");
                }
                const TheoremVertexId leaf =
                    copied_vertex(layered, copy, boundary.leaf);
                if (!signature_workspace.contains(leaf)) {
                    throw std::logic_error(
                        "a copied boundary leaf is absent from its tree");
                }
                const CanonicalSignature signature =
                    signature_workspace.signature(leaf);
                const TheoremEdgeRecord& source =
                    parent.edge(boundary.shortcut);
                if (signature.isolation_primary !=
                            source.canonical_signature.isolation_primary ||
                    signature.isolation_secondary !=
                        source.canonical_signature.isolation_secondary) {
                    throw std::logic_error(
                        "a copied boundary path changed its semantic isolation");
                }

                const auto position =
                    parent_to_compact.find(boundary.shortcut);
                if (position == parent_to_compact.end()) {
                    throw std::logic_error(
                        "a copied boundary lost its same-copy record");
                }
                const std::size_t compact = position->second;
                if (!same_copy_edge[copy][compact].has_value()) {
                    throw std::logic_error(
                        "a copied boundary lost its same-copy record");
                }
                TheoremEdgeId cloned_boundary =
                    *same_copy_edge[copy][compact];
                if (child.edge(cloned_boundary).canonical_signature !=
                    signature) {
                    TheoremEdgeSpec boundary_spec;
                    boundary_spec.from =
                        spec.direction == InvariantTreeDirection::Out
                            ? spec.steiner
                            : leaf;
                    boundary_spec.to =
                        spec.direction == InvariantTreeDirection::Out
                            ? leaf
                            : spec.steiner;
                    boundary_spec.weight = source.weight;
                    boundary_spec.role =
                        signature.objective_defect == CanonicalValue{}
                            ? TheoremEdgeRole::Real
                            : TheoremEdgeRole::Auxiliary;
                    boundary_spec.negative_hop = source.negative_hop;
                    boundary_spec.generation = source.generation;
                    boundary_spec.canonical_signature = signature;
                    cloned_boundary = child.add_edge(
                        std::move(boundary_spec));
                    edge_to_parent.push_back(boundary.shortcut);
                    desired_hop_class.push_back(source.negative_hop);
                }
                boundary_override.emplace(boundary.shortcut,
                                          cloned_boundary);
                spec.boundary_shortcuts.push_back(InvariantBoundarySpec{
                    leaf, cloned_boundary});
            }
            child_forest.push_back(std::move(spec));
        }
    }

    // freeze_negative_hops() records the frozen-state bit; reapplying the
    // construction's explicit classes afterwards also handles a sampled
    // connector whose current weight is exactly zero.
    child.freeze_negative_hops();
    for (TheoremEdgeId id = 0; id < child.edge_count(); ++id) {
        child.reclassify_edge(id, desired_hop_class[id]);
    }
    if (validate_structures) {
        child.validate().throw_if_invalid();
    }

    return ChildConstruction{
        std::move(child), std::move(vertex_to_parent),
        std::move(edge_to_parent), std::move(child_forest),
        child_forest_signature_stats};
}

}  // namespace

void verify_theorem_search_potential(
    const TheoremGraph& parent, const std::vector<double>& potential,
    TheoremPotentialTolerance tolerance) {
    validate_tolerance(tolerance);
    if (potential.size() != parent.vertex_count()) {
        throw std::invalid_argument(
            "a theorem potential must contain one label per parent vertex");
    }
    for (const double value : potential) {
        if (!std::isfinite(value)) {
            throw std::invalid_argument(
                "theorem potential labels must be finite");
        }
    }

    for (const TheoremEdgeId id :
         parent.active_edge_ids(TheoremGraphViewKind::Search)) {
        const TheoremEdgeRecord& edge = parent.edge(id);
        if (edge.is_negative_hop()) {
            continue;
        }
        const long double reduced =
            static_cast<long double>(edge.weight) +
            static_cast<long double>(potential[edge.from]) -
            static_cast<long double>(potential[edge.to]);
        const long double scale = std::max(
            {1.0L, std::abs(static_cast<long double>(edge.weight)),
             std::abs(static_cast<long double>(potential[edge.from])),
             std::abs(static_cast<long double>(potential[edge.to])),
             std::abs(reduced)});
        const long double allowed =
            static_cast<long double>(tolerance.absolute) +
            static_cast<long double>(tolerance.relative) * scale;
        if (!std::isfinite(reduced) || reduced < -allowed) {
            throw std::logic_error(
                "projected potential makes active non-frozen Search edge " +
                std::to_string(id) + " negative");
        }
    }
}

TheoremPotentialBridgeResult compute_theorem_betweenness_potential(
    TheoremGraph& parent,
    const std::vector<TheoremVertexId>& sampled_negative_vertices,
    std::size_t hop_bound, const TheoremPotentialOracle& oracle,
    TheoremPotentialOptions options) {
    validate_tolerance(options.tolerance);
    if (!oracle) {
        throw std::invalid_argument(
            "a theorem recursive-potential oracle is required");
    }
    if (!parent.negative_hops_frozen()) {
        throw std::logic_error(
            "theorem betweenness reduction requires frozen hop classes");
    }
    if (options.validate_structures) {
        parent.validate().throw_if_invalid();
    }

    MaterializedTheoremView materialized =
        materialize_theorem_search_graph(parent);
    BetweennessFixingGraph layered = build_betweenness_fixing_graph(
        materialized.graph, materialized.layered_metadata,
        sampled_negative_vertices, hop_bound,
        BetweennessConstraintPolicy::include_all_active_nonnegative,
        options.layer_shift);
    static const std::vector<InvariantTreeSpec> empty_forest;
    const std::vector<InvariantTreeSpec>& parent_forest =
        options.parent_invariant_forest == nullptr
            ? empty_forest
            : *options.parent_invariant_forest;
    ChildConstruction child =
        build_child_graph(parent, materialized, layered, parent_forest,
                          options.validate_structures);

    SsspResult oracle_result = oracle(
        child.graph, layered.implicit_source_seeds,
        child.vertex_to_parent, child.initial_forest);
    std::vector<double> parent_potential;
    bool applied = false;
    if (!oracle_result.has_reachable_negative_cycle()) {
        if (oracle_result.distance.size() != child.graph.vertex_count()) {
            throw std::invalid_argument(
                "a successful recursive oracle returned the wrong number "
                "of labels");
        }
        parent_potential = project_betweenness_potential(
            layered, oracle_result.distance);
        verify_theorem_search_potential(
            parent, parent_potential, options.tolerance);

        if (options.apply_to_parent) {
            std::vector<NegativeHopClass> frozen_class;
            frozen_class.reserve(parent.edge_count());
            for (TheoremEdgeId id = 0; id < parent.edge_count(); ++id) {
                frozen_class.push_back(parent.edge(id).negative_hop);
            }
            parent.reweight(parent_potential);
            for (TheoremEdgeId id = 0; id < parent.edge_count(); ++id) {
                if (parent.edge(id).negative_hop != frozen_class[id]) {
                    throw std::logic_error(
                        "applying a theorem potential changed a frozen hop "
                        "class");
                }
            }
            applied = true;
        }
    }

    return TheoremPotentialBridgeResult{
        std::move(materialized),
        std::move(layered),
        std::move(child.graph),
        std::move(child.vertex_to_parent),
        std::move(child.edge_to_parent),
        std::move(child.initial_forest),
        child.forest_signature_stats,
        std::move(oracle_result),
        std::move(parent_potential),
        applied,
    };
}

SsspResult exact_hybrid_theorem_potential_oracle_for_tests(
    const TheoremGraph& child,
    const std::vector<DistanceSeed>& implicit_source_seeds,
    const std::vector<TheoremVertexId>& child_to_parent,
    const std::vector<InvariantTreeSpec>& child_initial_forest) {
    if (child_to_parent.size() != child.vertex_count()) {
        throw std::invalid_argument(
            "test oracle received a malformed child-to-parent map");
    }
    (void)child_initial_forest;
    const DirectedGraph objective = child.real_objective_view().materialize();
    return hybrid_bellman_ford(objective, implicit_source_seeds);
}

}  // namespace albf
