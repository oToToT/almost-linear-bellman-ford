#pragma once

#include "albf/graph.hpp"

#include <cstdint>

// C ABI of Proposed_Order.hint_fill_impl. The caller owns m+k scratch arcs.
extern "C" albf::Edge* albf_hint_fill(const albf::Edge* edges, const std::uint64_t* ids,
                                      std::uint64_t m, std::int64_t k, std::int64_t size,
                                      albf::Edge* scratch);
