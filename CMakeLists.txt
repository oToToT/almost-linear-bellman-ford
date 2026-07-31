cmake_minimum_required(VERSION 3.16)

project(almost_linear_bellman_ford LANGUAGES CXX)

include(CTest)

function(albf_enable_warnings target)
    if(MSVC)
        target_compile_options(${target} PRIVATE /W4 /permissive-)
    else()
        target_compile_options(${target} PRIVATE -Wall -Wextra -Wpedantic)
    endif()
endfunction()

add_library(albf
    src/almost_linear.cpp
    src/bellman_ford.cpp
)
target_include_directories(albf PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}/include")
target_compile_features(albf PUBLIC cxx_std_17)
set_target_properties(albf PROPERTIES CXX_EXTENSIONS OFF)
albf_enable_warnings(albf)

add_executable(albf_benchmark bench/benchmark.cpp)
target_link_libraries(albf_benchmark PRIVATE albf)
albf_enable_warnings(albf_benchmark)

if(BUILD_TESTING)
    target_compile_definitions(albf PRIVATE ALBF_TESTING=1)

    add_executable(bellman_ford_test tests/bellman_ford_test.cpp)
    target_link_libraries(bellman_ford_test PRIVATE albf)
    albf_enable_warnings(bellman_ford_test)
    add_test(NAME bellman_ford_test COMMAND bellman_ford_test)

    add_executable(almost_linear_test tests/almost_linear_test.cpp)
    target_link_libraries(almost_linear_test PRIVATE albf)
    albf_enable_warnings(almost_linear_test)
    add_test(NAME almost_linear_test COMMAND almost_linear_test)

    add_test(
        NAME benchmark_smoke_test
        COMMAND albf_benchmark
                --sizes 8
                --density 2
                --samples 1
                --family both)
endif()
