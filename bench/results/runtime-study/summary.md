# Runtime study summary

Medians are across 2 graph seeds × 3 repeats per size.

| input edges | Bellman–Ford | Shortcutting | Almost-linear engineering |
| ---: | ---: | ---: | ---: |
| 48 | 792.00 ns | 661.06 µs | 1.15 ms |
| 96 | 1.27 µs | 4.53 ms | 12.22 ms |
| 192 | 1.83 µs | 33.06 ms | 42.45 ms |

## Workload and intermediate expansion

Peak cells show median materialized edges and the multiple of the input
edge count. The generated workload intentionally contains many negative edges.

| input edges | median negative edges | Shortcutting peak | Almost-linear peak |
| ---: | ---: | ---: | ---: |
| 48 | 40 (84%) | 843 (18×) | 1,612 (34×) |
| 96 | 75 (78%) | 5,413 (56×) | 33,872 (353×) |
| 192 | 146 (76%) | 34,037 (177×) | 68,408 (356×) |

Descriptive log–log fits use size medians
at least 100.00 µs. They are diagnostics, not asymptotic estimates.

- Bellman–Ford: not fit
- Shortcutting prototype: p = 2.82
- Almost-linear engineering: p = 2.60

The candidate implementations use non-paper engineering parameters and do not
substitute another solver when their intermediate graphs grow large.
