#pragma once

#include <cstddef>

namespace albf {

// Explicit instantiation of the asymptotic parameters used in
// arXiv:2607.19346v1.  The implementation uses base-two logarithms.  Since the
// paper does not give the sufficiently-large leading constant in
// h=Theta(log^10 n), the default multiplies by log2(log2(n)+1): this eventually
// dominates any hidden fixed constant while remaining polylogarithmic.  Any
// caller override is an engineering/test profile.
struct TheoremParameters {
    std::size_t vertex_count = 0;
    std::size_t b = 1;
    std::size_t h = 1;
    std::size_t base_negative_vertices = 1;
    bool paper_parameterization = true;
};

struct TheoremParameterOverrides {
    // Zero selects the paper formula.
    std::size_t b = 0;
    std::size_t h = 0;
    std::size_t base_negative_vertices = 0;
};

[[nodiscard]] TheoremParameters instantiate_theorem_parameters(
    std::size_t vertex_count,
    TheoremParameterOverrides overrides = {});

}  // namespace albf
