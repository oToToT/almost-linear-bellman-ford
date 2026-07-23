#pragma once

#include <cstddef>

namespace albf {

// Explicit instantiation of the asymptotic parameters used in
// arXiv:2607.19346v1.  The implementation uses base-two logarithms.  The paper
// does not give the sufficiently-large constants in h=Theta(log^10 n) or
// h*b*log^(C+1)(n).  The executable therefore makes both choices explicit and
// fixed instead of silently growing an exponent with n.  Any caller override
// is an engineering/test profile.
struct TheoremParameters {
    std::size_t vertex_count = 0;
    std::size_t b = 2;
    std::size_t h = 1;
    std::size_t base_negative_vertices = 1;
    std::size_t lambda_log_exponent = 16;
    bool paper_parameterization = true;
};

struct TheoremParameterOverrides {
    // Zero selects the paper formula.  An explicit b must be at least two so
    // Bernoulli sampling can strictly reduce a recursive instance.
    std::size_t b = 0;
    std::size_t h = 0;
    std::size_t base_negative_vertices = 0;
    std::size_t lambda_log_exponent = 0;
};

[[nodiscard]] TheoremParameters instantiate_theorem_parameters(
    std::size_t vertex_count,
    TheoremParameterOverrides overrides = {});

}  // namespace albf
