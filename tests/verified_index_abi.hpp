#pragma once

#include "mikan/graph.hpp"

using IndexKey = unsigned __int128;
struct albf_row_range {
  std::int64_t first;
  std::int64_t last;
};

extern "C" IndexKey *albf_sparse_index(const mikan::Edge *edges, std::int64_t count);
extern "C" void albf_sparse_row(const IndexKey *keys, std::int64_t count, std::uint64_t vertex,
                                albf_row_range *range);

extern "C" std::uint64_t *albf_dfs_vertices(const mikan::Edge *edges, std::int64_t count,
                                            std::uint64_t source);
extern "C" std::int64_t albf_vertex_slot(const std::uint64_t *vertices, std::int64_t count,
                                         std::uint64_t vertex);

struct albf_dfs_result {
  std::int64_t count;
  std::uint64_t *discovery;
  std::uint64_t *finish;
  std::int64_t *marks;
};
extern "C" void albf_dfs_traverse(const mikan::Edge *edges, const IndexKey *keys, std::int64_t count,
                                  const std::uint64_t *directory, std::int64_t capacity,
                                  std::uint64_t source, albf_dfs_result *out);

struct albf_prepared_dfs {
  IndexKey *keys;
  std::uint64_t *directory;
  albf_dfs_result traversal;
};
extern "C" void albf_prepare_dfs(const mikan::Edge *edges, std::int64_t count, std::uint64_t source,
                                 albf_prepared_dfs *out);

struct albf_compact_edges {
  std::int64_t count;
  mikan::Edge *data;
};
struct albf_prepared_graph {
  albf_prepared_dfs dfs;
  albf_compact_edges arcs;
};
extern "C" void albf_prepare_graph(const mikan::Edge *edges, std::int64_t count, std::uint64_t source,
                                   albf_prepared_graph *out);
