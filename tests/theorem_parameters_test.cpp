#include "albf/theorem_parameters.hpp"

#include <iostream>
#include <stdexcept>
#include <string>

namespace {

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

void test_paper_formulas_and_overrides() {
    const albf::TheoremParameters p =
        albf::instantiate_theorem_parameters(16);
    // log2(16)=4, hence b=2^2=4 and the constructive hop formula is
    // ceil(4^10 * log2(5)) = 2,434,719.
    require(p.b == 4 && p.h == 2434719 &&
                p.base_negative_vertices == 4 &&
                p.paper_parameterization,
            "the explicit paper parameter formulas changed");

    albf::TheoremParameterOverrides overrides;
    overrides.b = 2;
    overrides.h = 3;
    overrides.base_negative_vertices = 1;
    const albf::TheoremParameters small =
        albf::instantiate_theorem_parameters(16, overrides);
    require(small.b == 2 && small.h == 3 &&
                small.base_negative_vertices == 1 &&
                !small.paper_parameterization,
            "engineering overrides were not applied exactly");
}

}  // namespace

int main() {
    try {
        test_paper_formulas_and_overrides();
    } catch (const std::exception& error) {
        std::cerr << "theorem_parameters_test failed: " << error.what()
                  << '\n';
        return 1;
    }
    std::cout << "theorem_parameters_test passed\n";
    return 0;
}
