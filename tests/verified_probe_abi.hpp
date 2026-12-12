#pragma once

#include "mikan/graph.hpp"

// The generated function accepts { i64, { i64, i64 } } edges and stores
// { i64*, { i1*, i1 } } in caller-owned memory on the 64-bit host ABI.
struct mikan_probe_result {
  std::int64_t *labels;
  bool *reached;
  bool solved;
};

static_assert(sizeof(mikan::Edge) == 24 && offsetof(mikan::Edge, to) == 8 &&
              offsetof(mikan::Edge, weight) == 16);
static_assert(sizeof(bool) == 1 && sizeof(mikan_probe_result) == 24 &&
              offsetof(mikan_probe_result, reached) == 8 && offsetof(mikan_probe_result, solved) == 16);

extern "C" void mikan_dense_probe(std::int64_t n, std::int64_t m, std::int64_t source,
                                  const mikan::Edge *edges, mikan_probe_result *out);
