#include "albf/theorem_parameters.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>
#include <string>

namespace albf {
namespace {

std::size_t checked_ceil(long double value, const char* name) {
    if (!std::isfinite(value) || value < 0.0L ||
        value > static_cast<long double>(
                    std::numeric_limits<std::size_t>::max())) {
        throw std::overflow_error(std::string(name) +
                                  " is outside the size_t range");
    }
    return static_cast<std::size_t>(std::ceil(value));
}

}  // namespace

TheoremParameters instantiate_theorem_parameters(
    std::size_t vertex_count, TheoremParameterOverrides overrides) {
    if (vertex_count == 0) {
        throw std::invalid_argument(
            "the theorem parameterization requires at least one vertex");
    }

    const long double logarithm = std::max(
        1.0L, std::log2(static_cast<long double>(vertex_count)));
    const std::size_t paper_b = checked_ceil(
        std::exp2(std::sqrt(logarithm)), "paper parameter b");
    // v1 states h = Theta(log^10 n) without the sufficiently-large leading
    // constant used by the unfolding argument.  Multiplying by an unbounded
    // log-log factor eventually dominates every hidden fixed constant and is
    // still polylogarithmic, hence it leaves the m^(1+o(1)) bound unchanged.
    const long double hop_constant_dominator = std::max(
        1.0L, std::log2(logarithm + 1.0L));
    const std::size_t paper_h = checked_ceil(
        std::pow(logarithm, 10.0L) * hop_constant_dominator,
        "paper hop parameter h");

    TheoremParameters result;
    result.vertex_count = vertex_count;
    result.b = overrides.b == 0 ? paper_b : overrides.b;
    result.h = overrides.h == 0 ? paper_h : overrides.h;
    result.base_negative_vertices =
        overrides.base_negative_vertices == 0
            ? result.b
            : overrides.base_negative_vertices;
    result.paper_parameterization =
        overrides.b == 0 && overrides.h == 0 &&
        overrides.base_negative_vertices == 0;

    if (result.b == 0 || result.h == 0 ||
        result.base_negative_vertices == 0) {
        throw std::invalid_argument(
            "all instantiated theorem parameters must be positive");
    }
    return result;
}

}  // namespace albf
