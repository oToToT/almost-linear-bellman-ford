#pragma once

#include "albf/config.hpp"

#include <stdexcept>

namespace albf {

// Distinguishes an audited proof-obligation failure from an ordinary runtime
// or structural error.  The theorem driver never substitutes another solver
// for either kind of failure.
class RuntimeProofCheckError : public std::runtime_error {
public:
    using std::runtime_error::runtime_error;
};

}  // namespace albf
