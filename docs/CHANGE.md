# RustLight change history

## Separate library code, regression tests and experiments

- Keep the 13 existing sessions and move regression theories to six downstream
  [test sessions](../tests/isabelle/). The TV dependency audit runs in
  `RustLight_TV_Tests`.
- Publish the same generated Rust packages in [src](../src/) and
  [unoptimized](../unoptimized/). The frozen optimizer reads the latter
  through the relative `stage1` link.
- Group the [tools](../tools/), [tests](../tests/) and [experiment drivers](../experiments/).
  The [repository guide](../README.md) lists the supported commands.

## 2026-12-30 — Organize the theories and bootstrap seed

- Group frontend proofs by syntax and move memory, proof and test modules
  into separate directories. Keep theory names and session imports stable.
- Separate TV representations, specifications, rules and tests. Group
  automation by the task each method performs. See [theories](../theories/).
- Move the direct export to `bootstrap/seed/`. Preserve
  the historical `stage1` path as a relative symlink for existing builds.

## 2026-12-17 — Format generated Stage 2 sources

- Regenerate the R1 parser, printer, utilities and runtime with the paired
  Stage 2 emitter. Preserve the AST, raw runtime files, Stage 1 and theories.
- Keep the root checksum manifest aligned with the formatted Rust files.

## 2026-12-17 — Publish the self-hosted frontend

- Keep the raw Isabelle export, its input map and its checksums in stage1/.
- Ship the result of Stage 2 with --preserve-api in the root Cargo package.
  The AST definition and raw runtime modules keep their original bytes.
- See [EXPORT.md](EXPORT.md) for replay and release checks.

## 2026-12-17 — Consolidate Isabelle checks under experiments

- Replace `prototype/check.sh` and `prototype/check_frontend.py` with
  `python3 experiments/check_new_frontend.py --stage2`. Omit `--stage2` for
  the Stage 1 frontend alone.
- Run `python3 experiments/export_stage2/check.py` for the former
  `prototype/check.py` syntax check. Its session now uses the frontend's
  byte and index representations. The two syntax assertions are unchanged.
- Move the shared `bench_l0` input to `theories/elab/fixtures/` so the
  semantics session can run independently of the experiment scripts.

## 2026-12-04 — Preserve enum qualifiers in generated Rust

- Represent the generic qualifier in paths such as `List::<A>::Nil` in patterns and expressions. Parsing and printing retain the position and values of the type arguments. The monomorphic evaluator continues to reject these generic forms.
- Verify the parser round trip, the surface-printing theorem and the split export with Isabelle2025. The optimizer can now process the full generated instruction modules for the checked128 x64 and sBPF suites.

## 2026-12-02 — Native bytes and bounded IDs in the split frontend export

Frontend commit `635208a` is published on `rustlight-theories`.
Isabelle2Rust's branch of the same name is at `d27f873`. Its two generic
changes cover runtime type names, byte literals at borrowed parameters,
and import resolution for generated identity calls. Both commits also
landed on Isabelle2Rust `main` (`8a0722a`), `dev` (`766d005`) and `afp`
(`c3b6418`). The RustLight export setup and AST definitions live in this
repository. Each backend branch passed its optimizer tests and both
identity import regression tests before publication.

The default frontend crate is now `theories/frontend/generated/split/export1`.
Its parser, printer and AST follow their theory modules. The merged export
remains available through the separate `RustLight_Frontend_Export` session.
Both entries import `RustLight_Export_Setup`. The driver, optimizer and
round-trip checks consume the split crate.

RustLight bytes wrap an Isabelle `8 word`. The setup represents them as Rust
`u8` and proves that both HOL character/byte conversions are inverses.
`EPanic` therefore carries `Option<List<u8>>`. A source-backed byte list
retains its buffer when entering the lexer. A linked byte list is collected
once. Reading or printing an ordinary byte list no longer converts each byte
through `BigInt`.

The AST uses a 64-bit index for symbol IDs, type variables, local and
generated IDs, and tuple projections. The Rust representation is `u64`.
`intern` now returns an optional table/ID pair. Callers propagate exhaustion
through the parser. The last representable position is valid, including for
lookup of an existing symbol. A larger tuple projection is rejected at parse
time. Integer literal parsing and printing retain arbitrary precision. The
three AST constructors that still contain a `BigInt` field are `LInt`,
`LChar` and `TyArray`. Parser fuel, text lengths and other unrestricted
HOL natural numbers continue to use the existing numeric setup.

Verification used Isabelle2025 and Rust 1.94.0. The limit check uses HOL
`integer` for the comparison against 2^64 so executable theory tests can
retain their existing natural-number patterns. The split export contains 28
Rust files. The optimizer processed all of them. Both builds passed 11
frontend tests, including all 256 byte values, a decoded panic payload,
indices at and above the u64 limit, and literals beyond 128 bits.
All 19 files in the seven-package corpus compiled after reprinting and
matched both the optimized frontend and their previous SHA-256 digests.

Commands run from the repository root:

```sh
isabelle build -e -d ../Isabelle2Rust -d theories RustLight_Frontend_Split RustLight_Semantics RustLight_TV
python3 experiments/check_new_frontend.py --stage2
python3 prototype/check_frontend.py
python3 prototype/check.py
cargo +1.94.0 test --all-targets --locked
```

The syntax, semantics and TV sessions built. The root crate passed all 30
tests. The independent syntax-only prototype passed its two tests at both
stages. The optional merged export also passed a locked offline Cargo check
in a temporary directory.

## 2026-12-02 — Native characters and source-backed token text

This round follows frontend commit `babdb1b` and uses the local Isabelle2Rust
commit `1c5b6ab`. The frontend export opts into Isabelle's abstract character
equations. Its Rust setup emits HOL characters as `u8`, compacts closed HOL
strings into static byte string literals, and uses native byte comparison,
length, prefix splitting and scanning for text. Generic HOL lists and
computed character lists can still use shared cons cells.

The slice entry point takes one owned copy into `Rc<[u8]>` so generated
closures can retain it. Tokens use ranges of that buffer. The original
`parse_module` and `parse_crate` word-list interface remains available and
collects input into contiguous bytes. Escaped and computed spellings may use
temporary lists. AST Unicode character literals still store scalar values.
The printer still returns the existing HOL word list at its public boundary.

During verification, an address comparison caught reconstructed cons cells
after whitespace and punctuation. Specializing text splits retained the
original suffix. Compiling the optimized frontend then exposed an extra
borrow at calls taking a byte slice. The backend now preserves a literal's
existing coercion for a parameter originally declared by reference.
The driver uses the existing owned/borrowed list conversion at the shared
Stage 1 and Stage 2 entry point.

The four acceptance commands listed below in the first frontend entry each
passed again. All 19 files from seven packages matched the baseline digests
and each printed package compiled. Both stages passed the five new byte-text
integration tests as well as the four existing frontend tests. The root
crate passed 30 tests. Additional commands and checks:

- `python3 prototype/check.py` built the syntax-only export and exercised its
  separately optimized Stage 2 crate.
- `cargo +1.94.0 test --all-targets --locked --manifest-path optimize/Cargo.toml`
  from Isabelle2Rust passed 175 library tests and four binary tests.
- An isolated Isabelle export generated Rust functions for bit construction,
  pattern matching, integer conversion and character ordering. Executing the
  Rust probe checked all 256 values and all 65,536 ordered pairs. Inspecting
  the high-bit-only case showed one mask operation.
- The token tests compare addresses and bytes for names, punctuation and
  quoted text, cover the compatibility word-list entry, Unicode scalars, the
  UTF-8 BOM, invalid input, escapes, and large signed integer conversions.

The full frontend's generated `RustLight.rs` went from 905,028 to
656,881 bytes in this round. The 1,875 remaining `Char::Char` occurrences
went to zero. The file size covers this module only.

| Stage 1 release benchmark | After function changes | After byte-text changes |
| --- | ---: | ---: |
| Parse, ms | 162.485 | 81.395 |
| Print, ms | 37.352 | 23.430 |

Values are separate medians of seven in-process passes on an Apple M5 with
Rust 1.94.0. Each pass processes the same 19 files (31,207 input bytes).
Input loading and process startup are outside both timers. These measurements
cover this corpus and include the driver conversions; peak memory was not measured.

## 2026-12-02 — Stage 1 frontend equations

The baseline is RustLightAST `bef9e32` with Isabelle2Rust `6e0babb`.
The matching backend patch was also published on main (`550f7ad`), dev
(`066a5d2`) and afp (`0b8412e`).

Classify a singleton type path by its spelling and handle qualified paths
separately. Recognize leading inner allow attributes with early exits and
retain the original suffix on failure. Print each binary operator by direct
dispatch and derive the parser lookup table from the same spelling and
precedence. Isabelle checks the read/write inverse for all 18 operators.
Frontend_Test also checks type classification and retained attribute suffixes.

| Stage 1 generated Rust | Baseline | After |
| --- | ---: | ---: |
| RustLight.rs bytes | 3,177,571 | 905,028 |
| Type classification, including helpers, lines | 19,368 | 140 |
| Inner lint handling, including helper, lines | 1,314 | 49 |
| equal_bop lines | 329 | 0 |

Acceptance used Isabelle2025 and Rust 1.94.0 from the repository root.

```sh
isabelle build -d ../Isabelle2Rust -d theories RustLight_Syntax RustLight_Semantics RustLight_TV
python3 experiments/check_new_frontend.py --stage2
python3 prototype/check_frontend.py
cargo +1.94.0 test --all-targets --locked
```

All four commands passed. Both frontend entry points exported Stage 1,
optimized the generated frontend, round-tripped and compiled 19 files from
seven packages. The two stages produced identical output and all 19 printed
files also matched their pre-change SHA-256 digests.
