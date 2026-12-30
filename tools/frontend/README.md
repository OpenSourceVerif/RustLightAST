# Frontend checks

This crate exercises the split Isabelle export in
`theories/frontend/generated/split/export1`. The [driver tests](tests/)
also run against the grouped frontend during bootstrap.

Run these commands from the repository root.

| Command | What it checks |
| --- | --- |
| `cargo +1.94.0 test --locked --test frontend` | [Integration tests](../../tests/rust/frontend.rs) on the published package |
| `python3 tools/frontend/check_driver.py` | Driver tests on the published package, with imports adapted in a temporary crate |
| `python3 tools/export/export_frontend.py` | Fresh split export, [layout](../export/frontend-layout/) and comparison with [R0](../../unoptimized/) |
| `python3 tools/frontend/check_new_frontend.py` | Split export, round trips and compilation of the example crates |

The [bootstrap script](https://github.com/OpenSourceVerif/Isabelle2Rust/blob/0d61407d631843e3196d7eaf6c4db237f3bcec4d/scripts/bootstrap-stage2.py)
uses [compare_frontends.py](compare_frontends.py) to compare ASTs, symbol order,
printer output and rejected inputs. Its three Python entry points under
`tools/` are relative links to the scripts in `tools/export/` and
`tools/frontend/`. The old driver and round-trip command under
`experiments/` also resolve here.
