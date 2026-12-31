# Regression tests

| Tests | Command from the repository root |
|---|---|
| [Isabelle regressions](isabelle/) and all core sessions | `make check-isabelle` |
| [Rust integration tests](rust/) and [frontend driver](../tools/frontend/) | `make check-rust` |
| [P4 contract and inventory checks](../tools/tv/goals/#tests) | Run the two standalone checks with the P4 source home |
| [TV cache integration](tv/test_cache.py) with the historical workspace layout | `python3 -B tests/tv/test_cache.py` |

The [fixtures](fixtures/) directory contains shared input files. Some integration
tests also read the adjacent RustLightOA checkout. See the [environment](../docs/EXPORT.md)
and [TV profiles](../tools/tv/) before running the corresponding checks.

[frontend.rs](frontend.rs) lets Cargo discover the shared tests both here
and in the two isolated copies created by the frozen bootstrap script.
