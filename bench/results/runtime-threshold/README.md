# Runtime threshold probe

This single-seed, single-repeat probe incrementally increased the generated
input until the almost-linear implementation completed in more than 10 seconds.
It is a threshold observation, not a statistically aggregated scaling study.

At 89 vertices and 534 edges, the almost-linear implementation took
48.9051913 seconds. Its explicitly materialized intermediate graph peaked at
4,092,719 vertices and 36,962,709 edges. The neighboring 88-vertex probe took
6.50981971 seconds, demonstrating a sharp, input-sensitive expansion cliff.

No alternate solver or size-based fallback was used.
