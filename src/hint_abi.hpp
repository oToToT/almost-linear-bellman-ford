#pragma once

#include "mikan/graph.hpp"

#include <cstdint>

// C ABI of Proposed_Order.hint_fill_impl. The caller owns m+k scratch arcs.
extern "C" mikan::Edge* mikan_hint_fill(const mikan::Edge* edges, const std::uint64_t* ids,
                                        std::uint64_t m, std::int64_t k, std::int64_t size,
                                        mikan::Edge* scratch);
