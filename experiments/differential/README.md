# Differential checks

Run these separately from the repository root with Rust 1.94.0 and the
[paired backend](../../docs/EXPORT.md). Each driver exports the evaluator
from the same RustLight_Semantics session.

| Command | Checked behavior |
|---|---|
| `python3 experiments/differential/evaluation/run_diff.py` | Values and panics |
| `python3 experiments/differential/elaboration/run_elab_diff.py` | Types and writability |
| `python3 experiments/differential/elaboration/run_resolve_diff.py` | Resolved bindings, paths and namespaces |
