# RustLightAST

On rustlight-theories, the root Cargo package is the Stage 1 export.
See [EXPORT.md](EXPORT.md) for reproduction, layout and comparison commands.
For Isabelle2Rust/main or RustLightOA/main, use RustLightAST/main instead.

```rust
use isabelle_exported::{Bytes::List, ast::Module, parser::parse_module,
    printer::print_module, util::initial_symtab, RustLight::Option};

let input = List::from_source(b"fn id(x: bool) -> bool { x }");
if let Option::Some((symbols, tree)) = parse_module(initial_symtab(), input) {
    let tree: Module = tree;
    let bytes = print_module(symbols, tree);
}
```

## Export the Isabelle RustLight theories

Run `./prototype/check.sh` to export the Isabelle frontend over
`theories/syntax/RL_Syntax.thy` and test the resulting Rust code with the
existing Stage-2 optimizer. Set `ISABELLE` to the Isabelle2025 executable
if it is outside your PATH. See [prototype/README.md](prototype/README.md)
for the generated files and the smaller syntax-only check.

## RustLight frontend from Isabelle

Both Isabelle exports use the BigInt numeric profile. The frontend must
preserve the exact value of integer literals during parsing and printing,
including magnitudes above `u128::MAX`. Range checks for a Rust integer type
belong to type checking or evaluation.

`theories/frontend/` parses Rust source into the `RL_Syntax` AST and prints
Rust back from that AST. Run the frontend checks with sibling checkouts of
Isabelle2Rust and RustLightOA.

```sh
python3 experiments/check_new_frontend.py
```

The script builds `RustLight_Frontend_Split` with Isabelle2025, then uses
Rust 1.94.0 to test the exported AST and check that the reprinted benchmark
crates compile. The generated Rust crate is under
`theories/frontend/generated/split/export1/`, with one module per theory.
The optional `RustLight_Frontend_Export` session produces the merged crate
under `theories/frontend/generated/export1/`. Add `--stage2` to run the existing
optimizer on the full export and compare both frontends on the same corpus.

To use the same parser in a theory, import `RustLight_Syntax.Rust_Import` and
write `rust_import example = "examples/hello.rs"`. A crate directory or a
directory of Rust source files also works. The command defines `example` as a
RustLight crate with a shared symbol table. Paths are relative to the importing
theory. Do a clean Isabelle build when adding or removing files from a
directory import.
