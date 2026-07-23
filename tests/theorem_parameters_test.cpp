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

template <typename Exception, typename Function>
void require_throws(Function&& function, const std::string& message) {
    try {
        function();
    } catch (const Exception&) {
        return;
    } catch (...) {
        throw std::runtime_error(message + " (wrong exception type)");
    }
    throw std::runtime_error(message + " (no exception)");
}

void test_paper_formulas_and_overrides() {
    const albf::TheoremParameters p =
        albf::instantiate_theorem_parameters(16);
    // log2(16)=4, hence b=2^2=4 and h=4^10=1,048,576.
    require(p.b == 4 && p.h == 1048576 &&
                p.base_negative_vertices == 4 &&
                p.lambda_log_exponent == 16 &&
                p.paper_parameterization,
            "the explicit paper parameter formulas changed");

    albf::TheoremParameterOverrides overrides;
    overrides.b = 2;
    overrides.h = 3;
    overrides.base_negative_vertices = 1;
    overrides.lambda_log_exponent = 7;
    const albf::TheoremParameters small =
        albf::instantiate_theorem_parameters(16, overrides);
    require(small.b == 2 && small.h == 3 &&
                small.base_negative_vertices == 1 &&
                small.lambda_log_exponent == 7 &&
                !small.paper_parameterization,
            "engineering overrides were not applied exactly");

    overrides.b = 1;
    require_throws<std::invalid_argument>(
        [&] {
            static_cast<void>(
                albf::instantiate_theorem_parameters(16, overrides));
        },
        "a nonshrinking b=1 override was accepted");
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
