# RustLightAST

A lightweight Rust subset AST, source parser, and printer in one crate.

```toml
[dependencies]
rustlightast = { path = "../RustLightAST" }
```

```rust
use rustlightast::{parse_rust_source, RustCodeGenerator};

fn main() -> Result<(), rustlightast::ParseError> {
    let module = parse_rust_source("fn identity(x: u32) -> u32 { x }", "example")?;
    println!("{}", RustCodeGenerator::new().generate_module_code(&module));
    Ok(())
}
```

- `rustlight_ast` defines the syntax tree.
- `rustlight_parser` converts supported Rust source into that tree.
- `rustlight_print` renders the tree as Rust source.

`parse_rust_type_facts` extracts declarations and signatures for analysis,
with function bodies omitted. Unsupported parser syntax returns `ParseError`.

Run tests with `cargo test --all-targets --locked`.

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
