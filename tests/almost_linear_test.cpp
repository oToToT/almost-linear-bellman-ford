#include "albf/almost_linear.hpp"

#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

namespace albf {
std::uint64_t count_preserved_boundaries_for_testing(
    const DirectedGraph &graph, Vertex source,
    const AlmostLinearOptions &options);

void verify_directional_history_birth_transfer_for_testing();

void verify_noncanonical_lazy_splice_for_testing();

void verify_implicit_fixing_leaf_for_testing(
    const DirectedGraph &graph, const std::vector<EdgeId> &sample,
    std::size_t hop_bound, std::size_t base_negative_vertices,
    std::uint64_t seed);
}

namespace {

void require(bool condition, const std::string &message) {
  if (!condition) {
    throw std::runtime_error(message);
  }
}

void require_same_result(const albf::SsspResult &actual,
                         const albf::SsspResult &expected,
                         const std::string &context) {
  require(actual.status == expected.status, context + ": status");
  if (expected.status == albf::SsspStatus::reachable_negative_cycle) {
    require(actual.distance.empty(),
            context + ": theorem solver should report existence only");
    return;
  }
  require(actual.distance.size() == expected.distance.size(),
          context + ": result size");
  for (albf::Vertex vertex = 0; vertex < expected.distance.size(); ++vertex) {
    const albf::DistanceLabel &left = actual.distance[vertex];
    const albf::DistanceLabel &right = expected.distance[vertex];
    require(left.kind == right.kind,
            context + ": distance kind at vertex " + std::to_string(vertex));
    if (right.kind == albf::DistanceKind::finite) {
      require(left.value == right.value,
              context + ": distance value at vertex " + std::to_string(vertex));
    }
  }
}

albf::AlmostLinearOptions practical_options(std::uint64_t seed,
                                            std::size_t hop_bound) {
  albf::AlmostLinearOptions options;
  options.random_seed = seed;
  options.branching_factor = 2;
  options.hop_bound = hop_bound;
  options.base_negative_vertices = 1;
  return options;
}

albf::AlmostLinearResult require_matches_bellman_ford(
    const albf::DirectedGraph &graph, albf::Vertex source,
    const albf::AlmostLinearOptions &options, const std::string &context) {
  const albf::SsspResult expected = albf::bellman_ford(graph, source);
  albf::AlmostLinearResult actual;
  try {
    actual = albf::almost_linear_bellman_ford(graph, source, options);
  } catch (const std::exception &error) {
    throw std::runtime_error(
        context + " (reference status " +
        (expected.status == albf::SsspStatus::success ? "success" :
                                                            "negative-cycle") +
        "): " + error.what());
  }
  require_same_result(actual.sssp, expected, context);
  require(actual.stats.recursion_calls >= 1,
          context + ": missing root call statistic");
  require(actual.stats.peak_vertices >= graph.vertex_count(),
          context + ": peak vertex statistic");
  require(actual.stats.peak_edges >= graph.edge_count(),
          context + ": peak edge statistic");
  require(!actual.stats.asymptotic_parameters,
          context + ": explicit parameters reported as asymptotic schedule");
  return actual;
}

void add_feasible_edge(albf::DirectedGraph &graph,
                       const std::vector<albf::Weight> &potential,
                       albf::Vertex from, albf::Vertex to,
                       albf::Weight reduced_cost) {
  require(reduced_cost >= 0, "test reduced cost must be nonnegative");
  const albf::Weight difference =
      albf::checked_weight_sub(potential[to], potential[from]);
  graph.add_edge(from, to, albf::checked_weight_add(reduced_cost, difference));
}

void test_recursive_potential_graph() {
  const std::vector<albf::Weight> potential{24, 10, -4, -18, 22, 8, -6, -20};
  albf::DirectedGraph graph(potential.size());
  for (albf::Vertex vertex = 0; vertex + 1 < potential.size(); ++vertex) {
    add_feasible_edge(graph, potential, vertex, vertex + 1,
                      static_cast<albf::Weight>(vertex % 3));
  }
  add_feasible_edge(graph, potential, 0, 1, 5); // Parallel.
  add_feasible_edge(graph, potential, 2, 0, 3);
  add_feasible_edge(graph, potential, 3, 6, 2);
  add_feasible_edge(graph, potential, 5, 2, 4);
  add_feasible_edge(graph, potential, 7, 4, 1);
  add_feasible_edge(graph, potential, 4, 4, 0); // Zero self-loop.

  const albf::AlmostLinearResult result =
      require_matches_bellman_ford(graph, 0, practical_options(UINT64_C(19), 1),
                                   "recursive potential graph");
  require(result.sssp.status == albf::SsspStatus::success,
          "feasible potentials must preclude negative cycles");
  require(result.stats.recursion_calls > 1,
          "negative-tail fixture did not recurse");
  require(result.stats.max_recursion_depth > 0,
          "recursive depth was not recorded");
  require(result.stats.shortcut_rounds > 0,
          "recursive fixture skipped shortcutting");
  require(result.stats.recursion_tree_input_edges > graph.edge_count(),
          "recursive edge volume was not recorded");
  require(result.stats.auxiliary_shortcut_edges_added > 0,
          "paper S6 edges were not kept auxiliary");
  require(result.stats.edge_scans > 0,
          "recursive edge scans were not recorded");
  require(result.stats.uniform_initial_closures_skipped > 0,
          "recursive universal-source closure was not elided");
}

void test_managed_frontier_rebuilds() {
  albf::DirectedGraph graph(5);
  for (albf::Vertex vertex = 0; vertex + 1 < graph.vertex_count(); ++vertex) {
    graph.add_edge(vertex, vertex + 1, -64);
  }

  const albf::AlmostLinearResult result = require_matches_bellman_ford(
      graph, 0, practical_options(UINT64_C(21), 1),
      "managed frontier rebuilds");

  require(result.stats.shortcut_rounds > 1,
          "managed-frontier fixture needs multiple shortcut rounds");
  require(result.stats.maintenance_rebuilds > 0,
          "managed-frontier fixture did not rebuild after reweighting");
  require(result.stats.shortcut_edges_added > 0,
          "managed-frontier fixture did not add shortcuts");
}

void test_owner_offset_is_part_of_boundary_tag() {
  // Maintenance reaches an old boundary through its unchanged canonical
  // tree path.  Its stored tag contains the outgoing owner's nonzero offset,
  // while the tree path itself does not.
  albf::DirectedGraph graph(18);
  graph.add_edge(0, 1, -507);
  graph.add_edge(3, 4, 489);
  graph.add_edge(4, 5, -391);
  graph.add_edge(13, 14, 290);
  graph.add_edge(10, 2, -490);
  graph.add_edge(11, 13, -603);
  graph.add_edge(10, 11, 222);
  graph.add_edge(2, 9, 258);
  graph.add_edge(6, 15, -167);
  graph.add_edge(13, 7, -1);
  graph.add_edge(6, 8, 536);
  graph.add_edge(9, 13, -62);
  graph.add_edge(0, 10, -160);
  graph.add_edge(8, 5, -490);
  graph.add_edge(7, 6, 132);
  graph.add_edge(5, 2, -168);
  graph.add_edge(14, 13, -250);
  graph.add_edge(0, 8, 30);
  graph.add_edge(15, 0, 716);
  graph.add_edge(14, 3, -256);
  graph.add_edge(6, 13, -49);
  albf::AlmostLinearOptions options;
  options.random_seed = UINT64_C(776112876258772843);
  options.branching_factor = 4;
  options.hop_bound = 1;
  options.base_negative_vertices = 1;
  const albf::AlmostLinearResult result = require_matches_bellman_ford(
      graph, 0, options, "managed boundary owner-tag offset");
  require(result.stats.maintenance_rebuilds > 0,
          "owner-tag fixture skipped maintenance");
  require(albf::count_preserved_boundaries_for_testing(
              graph, 0, options) > 0,
          "an unchanged boundary was not recognized with its owner offset");
}

void test_boundary_witness_tree_intersection() {
  // The zero cycle makes r reachable from r' exactly at the forward boundary
  // for center (r,r') = (0,1). The canonical r-to-r path is empty, so Section
  // 4.6 must keep the protected root instead of appending r again as a leaf.
  // Four negative edges force a later maintenance pass over that owner.
  albf::DirectedGraph graph(8);
  graph.add_edge(0, 1, -1);
  graph.add_edge(1, 0, 1);
  graph.add_edge(1, 2, 0);
  graph.add_edge(2, 3, -1);
  graph.add_edge(3, 4, 0);
  graph.add_edge(4, 5, -1);
  graph.add_edge(5, 6, 0);
  graph.add_edge(6, 7, -1);

  albf::AlmostLinearOptions options;
  options.random_seed = 3;
  options.branching_factor = 3;
  options.hop_bound = 5;
  options.base_negative_vertices = 1;
  const albf::AlmostLinearResult result = require_matches_bellman_ford(
      graph, 0, options, "boundary witness tree intersection");
  require(result.stats.maintenance_rebuilds > 0,
          "boundary-intersection fixture skipped tree maintenance");
}

void test_higher_tree_path_splicing() {
  // This deterministic seed exercises both outgoing and incoming higher-tree
  // splices, including owner identities captured through reverse_graph.
  albf::DirectedGraph graph(12);
  graph.add_edge(0, 1, -186);
  graph.add_edge(1, 2, 201);
  graph.add_edge(2, 3, -40);
  graph.add_edge(3, 4, 1);
  graph.add_edge(4, 5, 17);
  graph.add_edge(5, 6, -10);
  graph.add_edge(6, 7, -63);
  graph.add_edge(7, 8, -60);
  graph.add_edge(8, 9, 176);
  graph.add_edge(9, 10, -162);
  graph.add_edge(10, 11, 160);
  graph.add_edge(7, 7, 14);
  graph.add_edge(8, 2, 199);
  graph.add_edge(8, 11, 162);
  graph.add_edge(6, 4, 13);
  graph.add_edge(9, 1, -177);
  graph.add_edge(3, 4, -3);
  graph.add_edge(9, 10, -158);
  graph.add_edge(1, 5, 163);
  graph.add_edge(7, 11, 101);
  graph.add_edge(11, 3, -19);
  graph.add_edge(1, 11, 175);
  graph.add_edge(2, 11, -15);
  graph.add_edge(9, 2, 23);
  graph.add_edge(1, 1, 19);
  graph.add_edge(6, 0, 76);
  graph.add_edge(5, 8, -126);
  graph.add_edge(5, 5, 20);
  graph.add_edge(8, 8, 0);
  graph.add_edge(11, 2, 28);
  graph.add_edge(4, 4, 16);
  graph.add_edge(7, 1, -57);
  graph.add_edge(11, 7, -99);
  graph.add_edge(7, 3, 90);
  graph.add_edge(8, 2, 198);
  graph.add_edge(9, 0, 28);
  graph.add_edge(4, 2, 69);
  graph.add_edge(3, 0, 52);
  graph.add_edge(11, 1, -154);
  graph.add_edge(1, 11, 176);
  graph.add_edge(7, 8, -53);
  graph.add_edge(8, 6, 140);
  graph.add_edge(8, 11, 165);
  graph.add_edge(5, 10, -135);
  graph.add_edge(1, 8, 10);
  graph.add_edge(2, 11, -9);
  graph.add_edge(3, 1, -125);

  albf::AlmostLinearOptions options;
  options.random_seed = UINT64_C(0x12340047);
  options.branching_factor = 4;
  options.hop_bound = 2;
  options.base_negative_vertices = 1;
  const albf::AlmostLinearResult result = require_matches_bellman_ford(
      graph, 0, options, "higher-tree path splicing");
  require(result.stats.maintenance_tree_nodes_pruned > 0,
          "path-splicing fixture did not prune a lower owner");
  require(result.stats.maintenance_tree_arc_splices > 0,
          "removed lower shortcut was not spliced into a higher tree");
}

void test_equal_weight_diamond_isolation() {
  // Every branch of each diamond has the same integer length. Potentials make
  // all forward arcs negative before recursive reweighting, so shortcut
  // construction and later maintenance must consistently use the isolated
  // canonical path rather than relying on adjacency order.
  const std::vector<albf::Weight> potential{
      60, 50, 50, 40, 30, 30, 20, 10, 10, 0, -10, -10, -20};
  albf::DirectedGraph graph(potential.size());
  for (albf::Vertex root = 0; root + 3 < graph.vertex_count(); root += 3) {
    add_feasible_edge(graph, potential, root, root + 1, 0);
    add_feasible_edge(graph, potential, root, root + 2, 0);
    add_feasible_edge(graph, potential, root + 1, root + 3, 0);
    add_feasible_edge(graph, potential, root + 2, root + 3, 0);
    add_feasible_edge(graph, potential, root + 3, root, 3);
  }
  graph.add_edge(1, 2, 0);
  graph.add_edge(2, 1, 0);
  graph.add_edge(7, 8, 0);
  graph.add_edge(8, 7, 0);

  const albf::AlmostLinearOptions options =
      practical_options(UINT64_C(0x1a501a7e), 1);
  const albf::AlmostLinearResult first = require_matches_bellman_ford(
      graph, 0, options, "equal-weight diamond isolation");
  require(first.stats.shortcut_rounds > 0,
          "equal-weight diamond skipped shortcut construction");
  require(first.stats.maintenance_rebuilds > 0,
          "equal-weight diamond skipped maintained-boundary rebuilding");

  const albf::AlmostLinearResult replay =
      albf::almost_linear_bellman_ford(graph, 0, options);
  require_same_result(replay.sssp, first.sssp,
                      "equal-weight diamond deterministic replay");
  require(replay.stats.edge_scans == first.stats.edge_scans &&
              replay.stats.shortcut_edges_added ==
                  first.stats.shortcut_edges_added &&
              replay.stats.maintenance_tree_arc_splices ==
                  first.stats.maintenance_tree_arc_splices,
          "a fixed nonzero seed did not replay deterministically");
}

void test_boundary_edge_generations_are_distinct() {
  // A maintained level-2 owner first has an outgoing boundary edge with one
  // canonical label, then rebuilds the same endpoint with a different label
  // while replacing another old boundary through it.  Exactness belongs to
  // each removed edge generation, not merely to (owner, endpoint).
  albf::DirectedGraph graph(12);
  graph.add_edge(1, 8, 545);
  graph.add_edge(7, 5, -177);
  graph.add_edge(10, 4, 148);
  graph.add_edge(8, 11, -535);
  graph.add_edge(5, 6, -406);
  graph.add_edge(6, 5, 437);
  graph.add_edge(5, 10, 147);
  graph.add_edge(10, 2, 29);
  graph.add_edge(2, 3, -445);
  graph.add_edge(6, 4, 611);
  graph.add_edge(5, 9, 138);
  graph.add_edge(9, 10, -13);
  graph.add_edge(11, 6, 10);
  graph.add_edge(7, 8, 5);
  graph.add_edge(3, 5, 394);
  graph.add_edge(0, 2, -38);
  graph.add_edge(10, 1, -356);
  graph.add_edge(4, 11, -555);
  graph.add_edge(9, 7, 111);

  albf::AlmostLinearOptions options;
  options.random_seed = UINT64_C(6373616912399516135);
  options.branching_factor = 5;
  options.hop_bound = 1;
  options.base_negative_vertices = 1;
  const albf::AlmostLinearResult result = require_matches_bellman_ford(
      graph, 0, options, "distinct boundary-edge generations");
  require(result.stats.max_recursion_depth >= 2,
          "boundary-generation fixture did not reach its level-2 owner");
  require(result.stats.maintenance_rebuilds > 0 &&
              result.stats.maintenance_tree_nodes_pruned > 0 &&
              result.stats.maintenance_tree_arc_splices > 0,
          "boundary-generation fixture skipped maintained-tree replacement");
}

void test_all_nonnegative() {
  albf::DirectedGraph graph(7);
  graph.add_edge(0, 1, 9);
  graph.add_edge(0, 1, 3);
  graph.add_edge(0, 2, 1);
  graph.add_edge(2, 1, 1);
  graph.add_edge(1, 3, 4);
  graph.add_edge(2, 4, 7);
  graph.add_edge(4, 3, 1);
  graph.add_edge(3, 5, 2);
  graph.add_edge(5, 5, 0);

  const albf::AlmostLinearResult result = require_matches_bellman_ford(
      graph, 0, practical_options(UINT64_C(7), 2), "all-nonnegative graph");
  require(result.sssp.status == albf::SsspStatus::success,
          "nonnegative graph status");
  require(result.stats.edge_scans > 0,
          "nonnegative closure work was not counted");
  require(result.stats.recursion_tree_input_edges == graph.edge_count(),
          "normalization discarded a nonnegative parallel occurrence");
  require(result.sssp.distance[6].kind == albf::DistanceKind::unreachable,
          "isolated vertex must be unreachable");
}

void test_edgeless_reachable_instance() {
  albf::DirectedGraph graph(64);
  constexpr albf::Vertex source = 17;
  const albf::AlmostLinearOptions options =
      practical_options(UINT64_C(0xed6e1e55), 2);

  const albf::AlmostLinearResult result =
      albf::almost_linear_bellman_ford(graph, source, options);
  require_same_result(result.sssp, albf::bellman_ford(graph, source),
                      "edgeless reachable instance");
  require(result.stats.recursion_tree_input_edges == 0,
          "edgeless instance materialized an internal edge");
  require(result.sssp.distance[source].kind == albf::DistanceKind::finite &&
              result.sssp.distance[source].value == 0,
          "edgeless source label");
}

void test_billion_vertex_sparse_api() {
  constexpr std::size_t vertex_count = 1000000000;
  constexpr albf::Vertex source = vertex_count - 10;
  constexpr albf::Vertex middle = 17;
  constexpr albf::Vertex target = vertex_count / 2;
  albf::DirectedGraph graph(vertex_count);
  graph.add_edge(source, middle, -2);
  graph.add_edge(middle, target, 5);
  // This unreachable component must not enter the compact recursive instance.
  graph.add_edge(100, 101, -4);
  graph.add_edge(101, 100, 1);

  const albf::SparseAlmostLinearResult result =
      albf::almost_linear_bellman_ford_sparse(
          graph, source, practical_options(UINT64_C(0xb11110), 2));
  require(result.sssp.status == albf::SsspStatus::success,
          "billion-vertex sparse status");
  require(result.sssp.distance.size() == 3,
          "billion-vertex sparse label count");
  require(result.sssp.distance[0].vertex == middle &&
              result.sssp.distance[0].distance == -2 &&
              result.sssp.distance[1].vertex == target &&
              result.sssp.distance[1].distance == 3 &&
              result.sssp.distance[2].vertex == source &&
              result.sssp.distance[2].distance == 0,
          "billion-vertex sparse labels");
  require(result.stats.peak_vertices < 100,
          "sparse API allocated by declared vertex universe");
  require(result.stats.recursion_tree_input_edges == 2,
          "sparse API retained unreachable edges");
}

void test_default_parameter_schedule() {
  albf::DirectedGraph graph(7);
  graph.add_edge(0, 1, -5);
  graph.add_edge(1, 2, 2);
  graph.add_edge(2, 3, -4);
  graph.add_edge(3, 4, 7);
  graph.add_edge(0, 5, 3);
  graph.add_edge(5, 4, -1);

  albf::AlmostLinearOptions options;
  options.random_seed = UINT64_C(0xdefa017);
  const albf::AlmostLinearResult result =
      albf::almost_linear_bellman_ford(graph, 0, options);
  require_same_result(result.sssp, albf::bellman_ford(graph, 0),
                      "default parameter schedule");
  require(result.stats.asymptotic_parameters,
          "default parameters were not reported as the asymptotic schedule");
  // Vertex 6 is isolated, so the solver's internal source-reachable instance
  // has six vertices.
  const long double log_n = std::log2(6.0L);
  const std::size_t expected_h = static_cast<std::size_t>(std::ceil(
      std::exp2(2.0L * std::sqrt(std::sqrt(log_n)))));
  require(result.stats.hop_bound == expected_h,
          "default hop schedule does not match its asymptotic definition");
  require(result.stats.branching_factor >= 2 &&
              result.stats.base_negative_vertices ==
                  result.stats.branching_factor *
                      result.stats.branching_factor *
                      result.stats.branching_factor,
          "default branching/base parameters were not recorded");
}

// A descending-potential backbone gives every vertex but the last a negative
// out-edge, so the negative-vertex count tracks the vertex count.
albf::DirectedGraph descending_chain(std::size_t vertex_count,
                                     std::size_t extra_edges,
                                     std::uint64_t seed) {
  std::vector<albf::Weight> potential(vertex_count);
  for (albf::Vertex vertex = 0; vertex < vertex_count; ++vertex) {
    potential[vertex] =
        albf::checked_weight_mul(-64, static_cast<albf::Weight>(vertex));
  }
  albf::DirectedGraph graph(vertex_count);
  for (albf::Vertex vertex = 0; vertex + 1 < vertex_count; ++vertex) {
    add_feasible_edge(graph, potential, vertex, vertex + 1, 0);
  }
  std::mt19937_64 random(seed);
  for (std::size_t index = 0; index < extra_edges; ++index) {
    const albf::Vertex from =
        static_cast<albf::Vertex>(random() % vertex_count);
    const albf::Vertex to = static_cast<albf::Vertex>(random() % vertex_count);
    add_feasible_edge(graph, potential, from, to,
                      static_cast<albf::Weight>(1 + random() % 31));
  }
  return graph;
}

std::size_t count_negative_edges(const albf::DirectedGraph &graph) {
  std::size_t count = 0;
  for (const albf::Edge &edge : graph.edges()) {
    if (edge.weight < 0) {
      ++count;
    }
  }
  return count;
}

// The next two tests pin both ends of the documented parameter regime. The
// default schedule only starts a shortcut round once an instance carries more
// than b^3 negative vertices, so below that threshold it must answer from the
// exact few-hop base case. Above it, nested recursion and Section 4.6
// maintenance have to work -- and the scaling benchmark does not reach that
// far, so the coverage lives here instead.
void test_default_schedule_stays_in_base_case() {
  const albf::DirectedGraph graph =
      descending_chain(40, 80, UINT64_C(0xba5e));
  albf::AlmostLinearOptions options;
  options.random_seed = UINT64_C(0xba5ec0de);
  const albf::AlmostLinearResult result =
      albf::almost_linear_bellman_ford(graph, 0, options);
  require_same_result(result.sssp, albf::bellman_ford(graph, 0),
                      "default schedule base case");
  require(result.stats.asymptotic_parameters,
          "default schedule was not reported as the asymptotic schedule");
  require(count_negative_edges(graph) <= result.stats.base_negative_vertices,
          "base-case fixture is not below the b^3 threshold");
  require(result.stats.shortcut_rounds == 0,
          "sub-threshold instance should answer without shortcutting");
  require(result.stats.maintenance_rebuilds == 0,
          "sub-threshold instance should not run Section 4.6 maintenance");
}

void test_iterative_shortcutting_regime() {
  const albf::DirectedGraph graph =
      descending_chain(64, 192, UINT64_C(0xdeeb));
  albf::AlmostLinearOptions options;
  options.random_seed = UINT64_C(0xdeebc0de);
  options.branching_factor = 3;
  options.hop_bound = 2;
  options.base_negative_vertices = 8;
  const albf::AlmostLinearResult result = require_matches_bellman_ford(
      graph, 0, options, "iterative shortcutting regime");
  require(result.stats.max_recursion_depth >= 2,
          "iterative fixture did not nest a recursive betweenness reduction");
  require(result.stats.shortcut_rounds >= 2,
          "iterative fixture did not run a second shortcut round");
  require(result.stats.maintenance_rebuilds >= 1,
          "iterative fixture never reweighted an existing Steiner level");
  require(result.stats.maintenance_tree_nodes_pruned > 0,
          "Section 4.6 rebuild pruned no insertion-tree node");
}

void test_unreachable_negative_cycle() {
  albf::DirectedGraph graph(9);
  graph.add_edge(0, 1, -2);
  graph.add_edge(1, 2, 5);
  graph.add_edge(2, 3, -1);
  graph.add_edge(0, 4, 8);
  graph.add_edge(5, 6, -4);
  graph.add_edge(6, 5, 1);
  graph.add_edge(6, 7, 0);

  const albf::AlmostLinearResult result =
      require_matches_bellman_ford(graph, 0, practical_options(UINT64_C(31), 1),
                                   "unreachable negative cycle");
  require(result.sssp.status == albf::SsspStatus::success,
          "unreachable negative cycle changed status");
  for (albf::Vertex vertex = 5; vertex < 9; ++vertex) {
    require(result.sssp.distance[vertex].kind ==
                albf::DistanceKind::unreachable,
            "unreachable component classification");
  }
}

void test_reachable_negative_cycle() {
  albf::DirectedGraph graph(8);
  graph.add_edge(0, 1, 2);
  graph.add_edge(1, 2, -5);
  graph.add_edge(2, 1, 1);
  graph.add_edge(2, 3, 4);
  graph.add_edge(3, 4, 0);
  graph.add_edge(0, 5, 7);
  graph.add_edge(6, 6, -1); // Unreachable negative self-loop.

  const albf::AlmostLinearResult result = require_matches_bellman_ford(
      graph, 0, practical_options(UINT64_C(41), 2), "reachable negative cycle");
  require(result.sssp.status == albf::SsspStatus::reachable_negative_cycle,
          "reachable negative cycle status");
  require(result.sssp.distance.empty(),
          "the theorem solver should not run Bellman-Ford for -INF closure");
}

void test_parallel_and_zero_self_edges() {
  albf::DirectedGraph graph(6);
  graph.add_edge(0, 1, 8);
  graph.add_edge(0, 1, -3);
  graph.add_edge(0, 1, 2);
  graph.add_edge(1, 1, 0);
  graph.add_edge(1, 2, 5);
  graph.add_edge(2, 3, -2);
  graph.add_edge(3, 2, 2); // Zero-weight cycle.
  graph.add_edge(3, 4, 1);
  graph.add_edge(4, 4, 0);

  const albf::AlmostLinearResult result = require_matches_bellman_ford(
      graph, 0, practical_options(UINT64_C(53), 1), "parallel and self edges");
  require(result.sssp.status == albf::SsspStatus::success,
          "zero cycles must not be negative");
  require(result.sssp.distance[1].value == -3 &&
              result.sssp.distance[4].value == 1,
          "parallel/self-edge distances");
}

albf::DirectedGraph random_potential_graph(std::mt19937_64 &random,
                                           std::size_t vertex_count) {
  std::vector<albf::Weight> potential(vertex_count);
  for (albf::Weight &value : potential) {
    value = static_cast<albf::Weight>(random() % 41) - 20;
  }
  potential[0] = 20;
  potential[1] = -20;

  albf::DirectedGraph graph(vertex_count);
  for (albf::Vertex vertex = 0; vertex + 1 < vertex_count; ++vertex) {
    add_feasible_edge(graph, potential, vertex, vertex + 1,
                      static_cast<albf::Weight>(random() % 9));
  }
  for (albf::Vertex from = 0; from < vertex_count; ++from) {
    for (albf::Vertex to = 0; to < vertex_count; ++to) {
      if (random() % 100 < 32) {
        add_feasible_edge(graph, potential, from, to,
                          static_cast<albf::Weight>(random() % 9));
      }
    }
  }
  const albf::Vertex self = static_cast<albf::Vertex>(random() % vertex_count);
  graph.add_edge(self, self, 0);
  return graph;
}

void test_implicit_fixing_leaf_matches_explicit() {
  std::mt19937_64 random(UINT64_C(0x1f1c17eaf));
  for (std::size_t trial = 0; trial < 64; ++trial) {
    const std::size_t vertex_count = 4 + random() % 7;
    const albf::DirectedGraph graph =
        random_potential_graph(random, vertex_count);
    std::vector<albf::EdgeId> negative;
    for (albf::EdgeId id = 0; id < graph.edge_count(); ++id) {
      if (graph.edge(id).weight < 0) {
        negative.push_back(id);
      }
    }
    require(!negative.empty(),
            "fixing-leaf differential fixture has no negative edge");
    negative.resize(std::min<std::size_t>(negative.size(), 4));
    albf::verify_implicit_fixing_leaf_for_testing(
        graph, negative, 2 + trial % 3, negative.size(),
        UINT64_C(0x1f1c00000) + trial);
  }

  albf::DirectedGraph negative_cycle(4);
  const albf::EdgeId first = negative_cycle.add_edge(0, 1, -3);
  const albf::EdgeId second = negative_cycle.add_edge(1, 0, -2);
  negative_cycle.add_edge(1, 2, 1);
  negative_cycle.add_edge(2, 3, 0);
  albf::verify_implicit_fixing_leaf_for_testing(
      negative_cycle, {first, second}, 3, 2, UINT64_C(0xc1c1ef));
}

void test_random_potential_graphs() {
  std::mt19937_64 random(UINT64_C(0x5eed1234));
  std::size_t recursive_cases = 0;
  std::size_t maintained_cases = 0;
  std::uint64_t pruned_nodes = 0;
  for (std::size_t trial = 0; trial < 512; ++trial) {
    const std::size_t vertex_count = 4 + random() % 7;
    const albf::DirectedGraph graph =
        random_potential_graph(random, vertex_count);
    const albf::AlmostLinearResult result = require_matches_bellman_ford(
        graph, 0,
        practical_options(UINT64_C(0x9e3779b97f4a7c15) + trial, 1 + trial % 2),
        "random potential graph " + std::to_string(trial));
    require(result.sssp.status == albf::SsspStatus::success,
            "potential-generated graph has a negative cycle");
    if (result.stats.recursion_calls > 1) {
      ++recursive_cases;
    }
    if (result.stats.maintenance_rebuilds > 0) {
      ++maintained_cases;
    }
    pruned_nodes += result.stats.maintenance_tree_nodes_pruned;
  }
  require(recursive_cases >= 32, "random suite exercised recursion in only " +
                                     std::to_string(recursive_cases) +
                                     " cases");
  require(maintained_cases >= 4,
          "random suite exercised owner maintenance in only " +
              std::to_string(maintained_cases) + " cases");
  require(pruned_nodes > 0, "random suite never exercised tree pruning");
}

void test_random_reachable_negative_cycles() {
  std::mt19937_64 random(UINT64_C(0xc1c1e5eed));
  for (std::size_t trial = 0; trial < 128; ++trial) {
    const std::size_t vertex_count = 6 + random() % 7;
    albf::DirectedGraph graph = random_potential_graph(random, vertex_count);
    const albf::Vertex cycle_vertex =
        static_cast<albf::Vertex>(1 + random() % (vertex_count - 1));
    graph.add_edge(cycle_vertex, cycle_vertex, -1);

    const albf::AlmostLinearResult result = albf::almost_linear_bellman_ford(
        graph, 0,
        practical_options(UINT64_C(0x51a7e000) + trial, 1 + trial % 2));
    require(result.sssp.status == albf::SsspStatus::reachable_negative_cycle,
            "random reachable negative cycle " + std::to_string(trial));
    require(result.sssp.distance.empty(),
            "negative-cycle result unexpectedly contains fallback labels");
  }
}

void test_random_integer_graphs() {
  std::mt19937_64 random(UINT64_C(0x1a7e9e2));
  std::size_t maintained_cases = 0;
  for (std::size_t trial = 0; trial < 512; ++trial) {
    const std::size_t vertex_count = 4 + random() % 6;
    albf::DirectedGraph graph(vertex_count);
    for (albf::Vertex vertex = 1; vertex < vertex_count; ++vertex) {
      graph.add_edge(vertex - 1, vertex,
                     static_cast<albf::Weight>(random() % 21) - 8);
    }
    for (std::size_t edge = 0; edge < 3 * vertex_count; ++edge) {
      graph.add_edge(static_cast<albf::Vertex>(random() % vertex_count),
                     static_cast<albf::Vertex>(random() % vertex_count),
                     static_cast<albf::Weight>(random() % 21) - 8);
    }

    albf::AlmostLinearOptions options;
    options.random_seed = UINT64_C(0xd1ff3e000) + trial;
    options.branching_factor = 4;
    options.hop_bound = 1;
    options.base_negative_vertices = 1;
    const albf::AlmostLinearResult result = require_matches_bellman_ford(
        graph, 0, options,
        "random integer graph " + std::to_string(trial));
    if (result.stats.maintenance_rebuilds > 0) {
      ++maintained_cases;
    }
  }
  require(maintained_cases > 0,
          "integer fuzz never exercised owner maintenance");
}

void test_large_hop_bound_is_clamped() {
  albf::DirectedGraph graph(5);
  for (albf::Vertex vertex = 0; vertex + 1 < graph.vertex_count(); ++vertex) {
    graph.add_edge(vertex, vertex + 1, -1);
  }
  albf::AlmostLinearOptions options;
  options.random_seed = UINT64_C(0xc1a4f);
  options.branching_factor = 2;
  options.hop_bound = 1000000;
  options.base_negative_vertices = 1;
  const albf::AlmostLinearResult result = require_matches_bellman_ford(
      graph, 0, options, "large hop bound clamp");
  require(result.stats.peak_edges < 10000,
          "large configured h was materialized past the finite hop set");
}

void test_extreme_hop_bound_validation() {
  if constexpr (static_cast<std::uintmax_t>(
                    std::numeric_limits<std::size_t>::max()) >=
                static_cast<std::uintmax_t>(
                    std::numeric_limits<albf::Weight>::max())) {
    albf::DirectedGraph graph(2);
    graph.add_edge(0, 1, -1);
    albf::AlmostLinearOptions options;
    options.branching_factor = 2;
    options.hop_bound = static_cast<std::size_t>(
        std::numeric_limits<albf::Weight>::max());
    options.base_negative_vertices = 1;

    bool rejected = false;
    try {
      static_cast<void>(
          albf::almost_linear_bellman_ford(graph, 0, options));
    } catch (const std::overflow_error &) {
      rejected = true;
    }
    require(rejected, "INT64_MAX hop bound was not rejected before h+1");
  }
}

} // namespace

int main() {
  try {
    test_recursive_potential_graph();
    test_managed_frontier_rebuilds();
    test_owner_offset_is_part_of_boundary_tag();
    test_boundary_witness_tree_intersection();
    test_higher_tree_path_splicing();
    albf::verify_directional_history_birth_transfer_for_testing();
    albf::verify_noncanonical_lazy_splice_for_testing();
    test_equal_weight_diamond_isolation();
    test_boundary_edge_generations_are_distinct();
    test_all_nonnegative();
    test_edgeless_reachable_instance();
    test_billion_vertex_sparse_api();
    test_default_parameter_schedule();
    test_default_schedule_stays_in_base_case();
    test_iterative_shortcutting_regime();
    test_unreachable_negative_cycle();
    test_reachable_negative_cycle();
    test_parallel_and_zero_self_edges();
    test_implicit_fixing_leaf_matches_explicit();
    test_random_potential_graphs();
    test_random_integer_graphs();
    test_random_reachable_negative_cycles();
    test_large_hop_bound_is_clamped();
    test_extreme_hop_bound_validation();
  } catch (const std::exception &error) {
    std::cerr << "almost_linear_test failed: " << error.what() << '\n';
    return 1;
  }
  std::cout << "almost_linear_test passed\n";
  return 0;
}
