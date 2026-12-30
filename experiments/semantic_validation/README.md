# RustLight semantic validation

Run with the project Isabelle and Rust environments loaded. The first argument
is a new output directory under an existing parent.

```sh
experiments/semantic_validation/run.sh /path/to/new-output [generated-crates]
```

Without a corpus the suite uses standalone fixtures and the existing
`differential/evaluation/cases.rs`. The optional corpus contains both `<module>_stage1/src`
and `<module>_stage2/src` for each of the six Base Setup modules listed in
`prepare.py`. The runner copies them and adds nullary entry points to the copies.
Use only trusted inputs since the harness compiles and runs the Rust programs.

* `report.tsv` compares scalar observations from RustLight's Isabelle-generated
  evaluator and rustc with overflow checks enabled. The suite uses `validate_closed`.
  Both a scalar return and a caught panic require all model slots and heap
  cells to be retired. This tests the closed boundary, including pending
  assignment operands. The separate `validate_batch` entry point is available
  for inspection before unwinding. A compiler rejection is recorded
  separately and is never a behavioral match.
* `controls.tsv` records evaluator-only checks. These include deliberate
  type errors, invalid Rust and a diverging loop.
* `screen.tsv`, when a corpus is given, checks unwrapped declarations using
  `bool` for each type variable. Code 0 denotes acceptance, 1 a body rejection,
  and 2 an unmet signature condition. This screen does not execute the functions.
* `versions.txt`, `sources.sha256`, `suite/inputs.sha256` and the per-crate
  compiler logs record the inputs and environment. `report.py` lists the
  expected compiler rejections for the pinned fixtures.

A match is evidence about one RustLight execution. This harness does not run the
HOL source function, establish input coverage, or replace Rust's borrow checker.

For the two-stage generated corpus, the exported Rust interpreter and
native execution, see [three-way semantic validation](three_way/README.md).
