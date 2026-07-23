# Runtime study summary

Medians are across 2 graph seeds × 3 repeats per size. `R` and `S`
count resource and safety fallback runs.

| input edges | Bellman–Ford | Shortcutting | Almost-linear engineering | fallback counts (shortcut / almost) |
| ---: | ---: | ---: | ---: | ---: |
| 48 | 1.29 µs | 1.10 ms | 2.19 ms | R0/S0; R0/S0 |
| 96 | 2.08 µs | 7.60 ms | 24.37 ms | R0/S0; R0/S0 |
| 192 | 3.50 µs | 66.05 ms | 315.90 ms | R0/S0; R0/S0 |
| 288 | 5.44 µs | 352.76 ms | 540.98 ms | R0/S0; R6/S0 |
| 384 | 8.15 µs | 991.16 ms | 876.38 ms | R3/S0; R6/S0 |
| 576 | 8.71 µs | 1.316 s | 409.35 ms | R6/S0; R6/S0 |
| 768 | 12.48 µs | 1.340 s | 530.08 ms | R6/S0; R6/S0 |
| 1536 | 27.69 µs | 1.077 s | 1.493 s | R6/S0; R6/S0 |
| 3072 | 51.48 µs | 555.94 ms | 461.54 ms | R6/S0; R6/S0 |
| 6144 | 105.48 µs | 1.910 s | 1.702 s | R6/S0; R6/S0 |
| 12288 | 202.52 µs | 7.715 s | 2.608 s | R6/S0; R6/S0 |

## Workload and intermediate expansion

Peak cells show median materialized edges and the multiple of the input
edge count. The generated workload intentionally contains many negative edges.

| input edges | median negative edges | Shortcutting peak | Almost-linear peak |
| ---: | ---: | ---: | ---: |
| 48 | 40 (84%) | 843 (18×) | 2,824 (59×) |
| 96 | 75 (78%) | 5,413 (56×) | 33,804 (352×) |
| 192 | 146 (76%) | 34,037 (177×) | 386,929 (2,015×) |
| 288 | 224 (78%) | 122,457 (425×) | 610,228 (2,119×) |
| 384 | 310 (81%) | 262,168 (683×) | 821,378 (2,139×) |
| 576 | 460 (80%) | 328,208 (570×) | 246,618 (428×) |
| 768 | 612 (80%) | 317,488 (413×) | 326,729 (425×) |
| 1,536 | 1,214 (79%) | 317,612 (207×) | 656,937 (428×) |
| 3,072 | 2,428 (79%) | 303,504 (99×) | 208,922 (68×) |
| 6,144 | 4,879 (79%) | 820,736 (134×) | 508,622 (83×) |
| 12,288 | 9,717 (79%) | 2,689,671 (219×) | 733,942 (60×) |

A larger input can run faster after a resource fallback: the cap stops an
expensive layered construction earlier and transfers the instance to the exact
hybrid base solver. Do not interpret the fallback-marked tail as one smooth
scaling regime with the unflagged points.

Descriptive log–log fits use only size medians whose runs are all
unflagged and at least 100.00 µs. They are diagnostics, not asymptotic estimates.

- Bellman–Ford: not fit
- Shortcutting prototype: p = 3.18
- Almost-linear engineering: p = 3.59

The candidate implementations use non-paper engineering parameters. A marked
fallback preserves correctness but leaves the theorem execution profile.
