#pragma once

// CMake publishes this definition to every target that links albf.  Keep a
// default for consumers that build the sources without CMake.
#ifndef ALBF_ENABLE_RUNTIME_PROOF_CHECKS
#define ALBF_ENABLE_RUNTIME_PROOF_CHECKS 0
#endif

namespace albf {

// Runtime proof checks deliberately change the execution profile: they use
// exact reference computations and exhaustive structural validation.  The
// value is compile-time so normal builds do not carry a hidden runtime cost.
inline constexpr bool runtime_proof_checks_enabled =
    ALBF_ENABLE_RUNTIME_PROOF_CHECKS != 0;

}  // namespace albf
