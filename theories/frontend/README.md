# RustLight frontend

## Parsing and printing

[Lexer](lexer/Lexer.thy) supplies tokens to the [parser](parser/Parser.thy).
The parser separates types, expressions and items. It shares
[expression precedence](parser/Expr_Precedence.thy) with the
[printer](printer/Printer.thy).

[Rust_Import](import/Rust_Import.thy) loads the ML implementation of
`rust_import`. [Frontend_Test](../../tests/isabelle/syntax/Frontend_Test.thy) exercises the command
on a [sample crate](../../tests/fixtures/import_crate/). Both use paths relative to
the theory that loads the file.

## Round-trip proofs

Start with [Roundtrip_Module](parser_correctness/modules/Roundtrip_Module.thy).
If parsing from `initial_symtab` succeeds, `parser_printer_module_roundtrip`
shows that printing and reparsing with the returned symbol table recovers
the same module AST.

Under [parser_correctness](parser_correctness/), find supporting lemmas by
syntax category. The directories cover tokens, types, generics, patterns,
expressions, operators, calls, control flow, statements, items and modules.
The [subtraction checks](parser_correctness/subtraction/) and the module proof
belong to the `RustLight_Subtraction_Check` session in [ROOT](../ROOT).

## Rust export

The [shared setup](export/RustLight_Export_Setup.thy) feeds the
[merged](export_merged/Export_RustLight.thy) and
[split](export_split/Export_RustLight_Split.thy) exports.
