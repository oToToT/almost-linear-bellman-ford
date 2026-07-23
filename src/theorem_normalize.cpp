#include "albf/theorem_normalize.hpp"

#include <algorithm>
#include <cmath>
#include <map>
#include <stdexcept>
#include <utility>

namespace albf {
namespace {

struct NegativeGroup {
    std::vector<TheoremEdgeId> edges;
    double minimum_weight = 0.0;
    TheoremEdgeVisibility shared_visibility =
        TheoremEdgeVisibility::None;
    bool contains_real_edge = false;
};

[[nodiscard]] TheoremEdgeVisibility path_shared_visibility(
    const NegativeGroup& group) {
    return group.shared_visibility;
}

}  // namespace

VersionedNormalizationResult normalize_current_negative_search_edges(
    TheoremGraph& graph) {
    // A new round freezes active physical signs only after normalization.
    // Inactive logical edges retain their birth hop class because maintained
    // trees may still use them as stable negative macros.
    graph.unfreeze_negative_hops();
    graph.reclassify_active_negative_hops_from_current_signs();

    std::map<TheoremVertexId, NegativeGroup> groups;
    for (const TheoremEdgeId id :
         graph.active_edge_ids(TheoremGraphViewKind::Search)) {
        const TheoremEdgeRecord& edge = graph.edge(id);
        if (!(edge.weight < 0.0)) {
            continue;
        }

        NegativeGroup& group = groups[edge.from];
        if (group.edges.empty() || edge.weight < group.minimum_weight) {
            group.minimum_weight = edge.weight;
        }
        group.edges.push_back(id);
        group.shared_visibility |= edge.visibility;
        group.contains_real_edge =
            group.contains_real_edge || edge.role == TheoremEdgeRole::Real;
    }

    VersionedNormalizationResult result;
    result.stars.reserve(groups.size());
    result.negative_centers.reserve(groups.size());

    for (auto& [tail, group] : groups) {
        if (group.edges.empty() || !std::isfinite(group.minimum_weight) ||
            !(group.minimum_weight < 0.0)) {
            throw std::logic_error(
                "negative-edge grouping produced an invalid minimum");
        }

        VersionedNegativeStar star;
        star.logical_tail = tail;
        star.entry = graph.add_original_vertex();
        star.exit = graph.add_original_vertex();
        star.minimum_weight = group.minimum_weight;
        star.replaced_edges = group.edges;
        star.spokes.reserve(group.edges.size());

        const TheoremEdgeRole shared_role =
            group.contains_real_edge ? TheoremEdgeRole::Real
                                     : TheoremEdgeRole::Auxiliary;
        const TheoremEdgeVisibility shared_visibility =
            path_shared_visibility(group);

        TheoremEdgeSpec connector_spec;
        connector_spec.from = tail;
        connector_spec.to = star.entry;
        connector_spec.weight = 0.0;
        connector_spec.role = shared_role;
        connector_spec.visibility = shared_visibility;
        connector_spec.negative_hop = NegativeHopClass::Nonnegative;
        connector_spec.canonical_signature = canonical_zero_signature();
        star.connector = graph.add_edge(std::move(connector_spec));

        TheoremEdgeSpec center_spec;
        center_spec.from = star.entry;
        center_spec.to = star.exit;
        center_spec.weight = group.minimum_weight;
        center_spec.role = shared_role;
        center_spec.visibility = shared_visibility;
        center_spec.negative_hop = NegativeHopClass::Negative;
        center_spec.canonical_signature = canonical_zero_signature();
        star.negative_center = graph.add_edge(std::move(center_spec));

        std::vector<TheoremEdgeReplacementRequest> replacements;
        replacements.reserve(group.edges.size());

        for (const TheoremEdgeId old_id : group.edges) {
            const TheoremEdgeRecord old = graph.edge(old_id);
            double spoke_weight = old.weight - group.minimum_weight;
            // Mathematically this is nonnegative.  Avoid retaining a negative
            // zero if both operands were the same IEEE-754 value.
            if (spoke_weight == 0.0) {
                spoke_weight = 0.0;
            }
            if (!std::isfinite(spoke_weight) || spoke_weight < 0.0) {
                throw std::overflow_error(
                    "normalization spoke weight is not finite/nonnegative");
            }

            TheoremEdgeSpec spoke_spec;
            spoke_spec.from = star.exit;
            spoke_spec.to = old.to;
            spoke_spec.weight = spoke_weight;
            spoke_spec.role = old.role;
            spoke_spec.visibility = old.visibility;
            spoke_spec.negative_hop = NegativeHopClass::Nonnegative;
            // The shared connector/center carry zero semantic mass.  Putting
            // the retired edge's whole signature on its private spoke makes
            // every three-edge replacement exactly compositional, including
            // its additive objective defect.
            spoke_spec.canonical_signature = old.canonical_signature;
            const TheoremEdgeId spoke =
                graph.add_edge(std::move(spoke_spec));
            star.spokes.push_back(spoke);
            replacements.push_back(TheoremEdgeReplacementRequest{
                old_id, {star.connector, star.negative_center, spoke}});
        }

        graph.replace_edges_batch(std::move(replacements));
        result.replaced_edge_count += group.edges.size();

        result.negative_centers.push_back(star.negative_center);
        result.stars.push_back(std::move(star));
    }

    graph.reclassify_active_negative_hops_from_current_signs();
    return result;
}

}  // namespace albf
