#pragma once

#include "albf/theorem_graph.hpp"

#include <cstddef>
#include <vector>

namespace albf {

// One fresh Lemma 1.2 star installed for all currently-negative search edges
// with the same tail.  The old logical edges are retained as inactive stable
// IDs and each resolves through connector -> negative_center -> spoke.
struct VersionedNegativeStar {
    TheoremVertexId logical_tail = 0;
    TheoremVertexId entry = 0;
    TheoremVertexId exit = 0;
    TheoremEdgeId connector = 0;
    TheoremEdgeId negative_center = 0;
    double minimum_weight = 0.0;
    std::vector<TheoremEdgeId> replaced_edges;
    std::vector<TheoremEdgeId> spokes;
};

struct VersionedNormalizationResult {
    std::vector<VersionedNegativeStar> stars;
    std::vector<TheoremEdgeId> negative_centers;
    std::size_t replaced_edge_count = 0;
};

// Applies Lemma 1.2 to every active Search edge whose *current* weight is
// negative.  This operation is intended for a round boundary, after the
// previous frozen-hop phase is over.  It unfreezes and reclassifies active
// physical hop signs, preserves inactive logical macros' historical classes,
// installs fresh level-zero endpoints, and records exact replacement paths
// for every retired negative edge.  The shared connector and center have zero
// semantic signature; each private spoke inherits its retired edge's complete
// signature, so every three-edge replacement preserves objective defect and
// both isolation sums exactly.
//
// Fresh endpoints are essential.  Reusing a previous negative center can make
// an S4/S5 shortcut enter the head of another live negative edge, violating
// I1, or route one logical shortcut through two negative centers.  Versioned
// stars avoid both problems while preserving every path weight and consuming
// exactly one negative hop per replaced edge.
[[nodiscard]] VersionedNormalizationResult
normalize_current_negative_search_edges(TheoremGraph& graph);

}  // namespace albf
