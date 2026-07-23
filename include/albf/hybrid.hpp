#pragma once

#include "albf/sssp.hpp"

#include <cstddef>
#include <optional>
#include <vector>

namespace albf {

// An initial label for the implicit super-source used by the hybrid
// Bellman--Ford/Dijkstra primitive. Duplicate vertices are allowed; the
// smallest label wins. Labels must be finite.
struct DistanceSeed {
    Vertex vertex;
    double distance = 0.0;
};

struct HopBoundedResult {
    // The minimum weight of a path that starts with one of the supplied labels
    // and uses at most max_negative_hops edges whose original weight is
    // negative. +infinity denotes an unreachable vertex.
    std::vector<double> distance;

    // A predecessor is supplied for every improved label where a concrete path
    // is known. Initial labels that remain optimal have no predecessor.
    std::vector<std::optional<Vertex>> predecessor;

    // Number of negative edges on the represented minimum-weight path. The
    // value is no_negative_hop_count for unreachable vertices.
    std::vector<std::size_t> negative_hops;
};

inline constexpr std::size_t no_negative_hop_count =
    static_cast<std::size_t>(-1);

// Computes the paper's exact h-negative-hop distances in
// O((h+1)(m+n log n)) time: close labels over nonnegative edges with Dijkstra,
// relax every negative edge once, and repeat. Edge signs are frozen from the
// input graph for the whole call.
//
// Throws std::out_of_range for an invalid source/seed and
// std::invalid_argument for an empty seed set, a non-finite seed label, or an
// invalid tolerance.
[[nodiscard]] HopBoundedResult hop_bounded_shortest_paths(
    const DirectedGraph& graph,
    Vertex source,
    std::size_t max_negative_hops,
    RelaxationTolerance tolerance = {});

[[nodiscard]] HopBoundedResult hop_bounded_shortest_paths(
    const DirectedGraph& graph,
    const std::vector<DistanceSeed>& seeds,
    std::size_t max_negative_hops,
    RelaxationTolerance tolerance = {});

// Equivalent to giving every vertex a zero-valued initial label. This is the
// convenient form used when constructing feasible potentials or detecting a
// negative cycle anywhere in the graph.
[[nodiscard]] HopBoundedResult all_vertices_hop_bounded_shortest_paths(
    const DirectedGraph& graph,
    std::size_t max_negative_hops,
    RelaxationTolerance tolerance = {});

// Runs the hybrid primitive to k and k+1 negative hops, where k is the number
// of vertices with a negative outgoing edge. A strict improvement in the extra
// layer witnesses a reachable negative cycle. As in bellman_ford(), vertices
// on or downstream of such a cycle receive -infinity and no predecessor.
[[nodiscard]] SsspResult hybrid_bellman_ford(
    const DirectedGraph& graph,
    Vertex source,
    RelaxationTolerance tolerance = {});

[[nodiscard]] SsspResult hybrid_bellman_ford(
    const DirectedGraph& graph,
    const std::vector<DistanceSeed>& seeds,
    RelaxationTolerance tolerance = {});

// Detects a negative cycle in any component by initializing every vertex to
// zero. In a cycle-free graph, the distances are a feasible Johnson potential:
// distance[v] <= distance[u] + w(u,v) for every edge (u,v).
[[nodiscard]] SsspResult hybrid_bellman_ford_all_vertices(
    const DirectedGraph& graph,
    RelaxationTolerance tolerance = {});

// Result of Lemma 1.2's negative-edge normalization. Original vertex IDs are
// preserved, and each original negative edge is represented by a three-edge
// path through a per-tail gadget. Thus every normalized vertex is incident to
// at most one negative edge, and a normalized negative edge is its tail's only
// outgoing edge and its head's only incoming edge.
struct NegativeEdgeNormalization {
    DirectedGraph graph;
    std::size_t original_vertex_count = 0;

    std::vector<Vertex> original_to_normalized;
    std::vector<std::optional<Vertex>> normalized_to_original;

    // Each entry lists the one-edge or three-edge normalized path replacing
    // the corresponding original edge.
    std::vector<std::vector<EdgeId>> original_edge_paths;

    // Exactly one entry per original negative vertex.
    std::vector<EdgeId> negative_edges;

    // Indexed by normalized vertex. Present exactly at the tails of the unique
    // normalized negative edges, enabling O(1) tail -> negative-edge lookup.
    std::vector<std::optional<EdgeId>> negative_edge_from_tail;
};

[[nodiscard]] NegativeEdgeNormalization normalize_negative_edges(
    const DirectedGraph& graph);

// Restricts normalized labels to the original vertices.
[[nodiscard]] std::vector<double> project_normalized_distances(
    const NegativeEdgeNormalization& normalization,
    const std::vector<double>& normalized_distances);

// Restricts a predecessor forest to original vertices. Gadget chains are
// contracted, so a path that used a normalized negative-edge gadget has the
// original tail as predecessor of the original head.
[[nodiscard]] std::vector<std::optional<Vertex>>
project_normalized_predecessors(
    const NegativeEdgeNormalization& normalization,
    const std::vector<std::optional<Vertex>>& normalized_predecessors);

}  // namespace albf
