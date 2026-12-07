#pragma once

#include "albf/graph.hpp"

// Each of nine directed edges, including each self-loop, is absent or has
// weight -2 or 1. Exercise every source on the same generated input.
template<class Visit>
void for_each_three_vertex_input(Visit visit) {
  for (unsigned mask = 0; mask < 19683; ++mask) {
    albf::DirectedGraph graph(3);
    auto digits = mask;
    for (albf::Vertex u = 0; u < 3; ++u) {
      for (albf::Vertex v = 0; v < 3; ++v) {
        const auto kind = digits % 3;
        digits /= 3;
        if (kind) graph.add_edge(u, v, kind == 1 ? -2 : 1);
      }
    }
    for (albf::Vertex s = 0; s < 3; ++s) visit(graph, s);
  }
}
