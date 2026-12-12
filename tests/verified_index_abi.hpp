#pragma once

#include "mikan/graph.hpp"

using IndexKey = unsigned __int128;
struct mikan_row_range {
  std::int64_t first;
  std::int64_t last;
};

extern "C" IndexKey *mikan_sparse_index(const mikan::Edge *edges, std::int64_t count);
extern "C" void mikan_sparse_row(const IndexKey *keys, std::int64_t count, std::uint64_t vertex,
                                 mikan_row_range *range);

extern "C" std::uint64_t *mikan_dfs_vertices(const mikan::Edge *edges, std::int64_t count,
                                             std::uint64_t source);
extern "C" std::int64_t mikan_vertex_slot(const std::uint64_t *vertices, std::int64_t count,
                                          std::uint64_t vertex);

struct mikan_dfs_result {
  std::int64_t count;
  std::uint64_t *discovery;
  std::uint64_t *finish;
  std::int64_t *marks;
};
extern "C" void mikan_dfs_traverse(const mikan::Edge *edges, const IndexKey *keys, std::int64_t count,
                                   const std::uint64_t *directory, std::int64_t capacity,
                                   std::uint64_t source, mikan_dfs_result *out);

struct mikan_prepared_dfs {
  IndexKey *keys;
  std::uint64_t *directory;
  mikan_dfs_result traversal;
};
extern "C" void mikan_prepare_dfs(const mikan::Edge *edges, std::int64_t count, std::uint64_t source,
                                  mikan_prepared_dfs *out);

struct mikan_compact_edges {
  std::int64_t count;
  mikan::Edge *data;
};
struct mikan_prepared_graph {
  mikan_prepared_dfs dfs;
  mikan_compact_edges arcs;
};
extern "C" void mikan_prepare_graph(const mikan::Edge *edges, std::int64_t count, std::uint64_t source,
                                    mikan_prepared_graph *out);
