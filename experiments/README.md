# RustLight experiments

| Directory | Research question |
|---|---|
| [differential](differential/) | Do evaluation, types and name resolution agree with rustc on their respective test matrices? |
| [export_stage2](export_stage2/) | Can the optimizer process the isolated syntax and traversal export? |
| [generated_semantics](generated_semantics/) | How do the generated functions behave in both stages? |
| [semantic_validation](semantic_validation/) | How do native execution and the formal semantics compare? |
| [numeric_adapters](numeric_adapters/) | How do the three numeric representations behave on the fixed corpus? |
| [tv](tv/) | Can the static checks be replayed on a saved inventory? |

Dataset sizes, expected outcomes and replay instructions belong to their
respective experiments. For new single-theory translation runs use
[tools/tv](../tools/tv/). The [frontend checks](../tools/frontend/) and
[regressions](../tests/) have separate entry points.

The former `diff_test`, `elab_diff_test`, `check_new_frontend.py`,
`frontend_driver` and single-theory TV paths remain as relative links.
