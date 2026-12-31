# RustLight tools

| Directory | Entry point | Input and result |
|---|---|---|
| [export](export/) | [export_frontend.py](export/export_frontend.py) | Export Isabelle theories, group Rust modules and check the unoptimized package |
| [frontend](frontend/) | [check_driver.py](frontend/check_driver.py) | Run frontend driver tests against a grouped package |
| [frontend](frontend/) | [check_new_frontend.py](frontend/check_new_frontend.py) | Round-trip Rust crates through the split frontend and compile them |
| [tv](tv/) | [verify.py](tv/verify.py) | Translate one theory, compile the packages and optionally run static checks |

The [release workflow](../docs/EXPORT.md) uses the exporter, driver and
[frontend comparison](frontend/compare_frontends.py) with the paired
Isabelle2Rust optimizer. The legacy tool paths at this level are relative
links. Preserve them when copying a checkout.
