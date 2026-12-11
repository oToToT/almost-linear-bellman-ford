#pragma once

#include "mikan/graph.hpp"

// Each of nine directed edges, including each self-loop, is absent or has
// weight -2 or 1. Exercise every source on the same generated input.
template<class Visit>
void for_each_three_vertex_input(Visit visit) {
  for (unsigned mask = 0; mask < 19683; ++mask) {
    mikan::DirectedGraph graph(3);
    auto digits = mask;
    for (mikan::Vertex u = 0; u < 3; ++u) {
      for (mikan::Vertex v = 0; v < 3; ++v) {
        const auto kind = digits % 3;
        digits /= 3;
        if (kind) graph.add_edge(u, v, kind == 1 ? -2 : 1);
      }
    }
    for (mikan::Vertex s = 0; s < 3; ++s) visit(graph, s);
  }
}
