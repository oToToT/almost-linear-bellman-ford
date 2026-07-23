cmake_minimum_required(VERSION 3.16)

project(almost_linear_bellman_ford LANGUAGES CXX)

option(ALBF_ENABLE_SANITIZERS "Build with AddressSanitizer and UndefinedBehaviorSanitizer" OFF)
option(ALBF_BUILD_TESTS "Build the test executables" ON)
option(
    ALBF_ENABLE_RUNTIME_PROOF_CHECKS
    "Compile expensive runtime checks for the paper's executable proof obligations"
    OFF)

add_library(albf
    src/almost_linear.cpp
    src/bellman_ford.cpp
    src/hybrid.cpp
    src/invariant.cpp
    src/layered.cpp
    src/shortcutting.cpp
    src/theorem_adapter.cpp
    src/theorem_graph.cpp
    src/theorem_normalize.cpp
    src/theorem_parameters.cpp
    src/theorem_potential.cpp
    src/theorem_shortcuts.cpp
)
target_include_directories(albf PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}/include")
target_compile_features(albf PUBLIC cxx_std_17)
if(ALBF_ENABLE_RUNTIME_PROOF_CHECKS)
    target_compile_definitions(albf PUBLIC ALBF_ENABLE_RUNTIME_PROOF_CHECKS=1)
else()
    target_compile_definitions(albf PUBLIC ALBF_ENABLE_RUNTIME_PROOF_CHECKS=0)
endif()

function(albf_enable_warnings target)
    if(MSVC)
        target_compile_options(${target} PRIVATE /W4 /permissive-)
    else()
        target_compile_options(${target} PRIVATE -Wall -Wextra -Wpedantic)
    endif()
endfunction()

albf_enable_warnings(albf)

if(ALBF_ENABLE_SANITIZERS)
    if(MSVC)
        message(FATAL_ERROR "ALBF_ENABLE_SANITIZERS is not supported with MSVC")
    endif()
    target_compile_options(albf PUBLIC -fsanitize=address,undefined -fno-omit-frame-pointer)
    target_link_options(albf PUBLIC -fsanitize=address,undefined -fno-omit-frame-pointer)
endif()

add_executable(albf_sssp apps/sssp.cpp)
target_link_libraries(albf_sssp PRIVATE albf)
albf_enable_warnings(albf_sssp)

add_executable(albf_benchmark bench/benchmark.cpp)
target_link_libraries(albf_benchmark PRIVATE albf)
albf_enable_warnings(albf_benchmark)

if(ALBF_BUILD_TESTS)
    include(CTest)

    add_executable(bellman_ford_test tests/bellman_ford_test.cpp)
    target_link_libraries(bellman_ford_test PRIVATE albf)
    albf_enable_warnings(bellman_ford_test)
    add_test(NAME bellman_ford_test COMMAND bellman_ford_test)

    add_executable(hybrid_test tests/hybrid_test.cpp)
    target_link_libraries(hybrid_test PRIVATE albf)
    albf_enable_warnings(hybrid_test)
    add_test(NAME hybrid_test COMMAND hybrid_test)

    add_executable(shortcutting_test tests/shortcutting_test.cpp)
    target_link_libraries(shortcutting_test PRIVATE albf)
    albf_enable_warnings(shortcutting_test)
    add_test(NAME shortcutting_test COMMAND shortcutting_test)

    add_executable(layered_test tests/layered_test.cpp)
    target_link_libraries(layered_test PRIVATE albf)
    albf_enable_warnings(layered_test)
    add_test(NAME layered_test COMMAND layered_test)

    add_executable(theorem_graph_test tests/theorem_graph_test.cpp)
    target_link_libraries(theorem_graph_test PRIVATE albf)
    albf_enable_warnings(theorem_graph_test)
    add_test(NAME theorem_graph_test COMMAND theorem_graph_test)

    add_executable(theorem_adapter_test tests/theorem_adapter_test.cpp)
    target_link_libraries(theorem_adapter_test PRIVATE albf)
    albf_enable_warnings(theorem_adapter_test)
    add_test(NAME theorem_adapter_test COMMAND theorem_adapter_test)

    add_executable(theorem_normalize_test tests/theorem_normalize_test.cpp)
    target_link_libraries(theorem_normalize_test PRIVATE albf)
    albf_enable_warnings(theorem_normalize_test)
    add_test(NAME theorem_normalize_test COMMAND theorem_normalize_test)

    add_executable(theorem_parameters_test tests/theorem_parameters_test.cpp)
    target_link_libraries(theorem_parameters_test PRIVATE albf)
    albf_enable_warnings(theorem_parameters_test)
    add_test(NAME theorem_parameters_test COMMAND theorem_parameters_test)

    add_executable(invariant_test tests/invariant_test.cpp)
    target_link_libraries(invariant_test PRIVATE albf)
    albf_enable_warnings(invariant_test)
    add_test(NAME invariant_test COMMAND invariant_test)

    add_executable(theorem_potential_test tests/theorem_potential_test.cpp)
    target_link_libraries(theorem_potential_test PRIVATE albf)
    albf_enable_warnings(theorem_potential_test)
    add_test(NAME theorem_potential_test COMMAND theorem_potential_test)

    add_executable(theorem_shortcuts_test tests/theorem_shortcuts_test.cpp)
    target_link_libraries(theorem_shortcuts_test PRIVATE albf)
    albf_enable_warnings(theorem_shortcuts_test)
    add_test(NAME theorem_shortcuts_test COMMAND theorem_shortcuts_test)

    add_executable(almost_linear_test tests/almost_linear_test.cpp)
    target_link_libraries(almost_linear_test PRIVATE albf)
    albf_enable_warnings(almost_linear_test)
    add_test(NAME almost_linear_test COMMAND almost_linear_test)

    add_executable(runtime_proof_checks_test
                   tests/runtime_proof_checks_test.cpp)
    target_link_libraries(runtime_proof_checks_test PRIVATE albf)
    albf_enable_warnings(runtime_proof_checks_test)
    add_test(NAME runtime_proof_checks_test COMMAND runtime_proof_checks_test)

    add_test(
        NAME cli_default_test
        COMMAND ${CMAKE_COMMAND}
                -DALBF_SSSP=$<TARGET_FILE:albf_sssp>
                -DGRAPH_INPUT=${CMAKE_CURRENT_SOURCE_DIR}/examples/classic.txt
                -P ${CMAKE_CURRENT_SOURCE_DIR}/tests/cli_default_test.cmake)

    # End-to-end integration guard: the benchmark itself differentially
    # verifies both candidate solvers against conventional Bellman--Ford.
    if(ALBF_ENABLE_RUNTIME_PROOF_CHECKS)
        # Exhaustive all-pairs hop audits deliberately dominate proof mode;
        # keep the integration fixture small while still exercising all three
        # solvers and their differential comparison.
        add_test(NAME benchmark_smoke COMMAND albf_benchmark
                 --vertices 8 --edges 16 --repeats 1)
    else()
        add_test(NAME benchmark_smoke COMMAND albf_benchmark
                 --vertices 16 --edges 48 --repeats 1)
    endif()
endif()
