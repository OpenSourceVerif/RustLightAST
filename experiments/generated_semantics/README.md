# Rust_Base_Setup through both stages

Run in an empty directory with the project environment, an isolated Isabelle
user home, and a release build of the Stage 2 optimizer. Use trusted theory
sources and Rust inputs. The test harness compiles and runs generated code.

~~~sh
set -eu
ast=/absolute/path/to/RustLightAST
translator=/absolute/path/to/Isabelle2Rust
optimizer=/absolute/path/to/target/release/cargo-opt
here="$ast/experiments/generated_semantics"
validation="$ast/experiments/semantic_validation"
python3 "$here/corpus.py" "$translator" "$optimizer"
isabelle build -b -o quick_and_dirty=false -d "$translator" -d "$ast/theories" RustLight_TV_Tests
cp "$here/Inspect.thy" "$here/Compare_Library.thy" .
isabelle process -l RustLight_Semantics -o quick_and_dirty=false -d "$translator" -d "$ast/theories" -T Inspect
python3 "$here/summarize.py" .
python3 "$here/assertions.py"
python3 "$here/cases.py" crates suite
python3 "$validation/native.py" suite
isabelle process -l RustLight_Semantics -o quick_and_dirty=false -d "$translator" -d "$ast/theories" -T Compare_Library
python3 "$validation/report.py" .
python3 "$here/pairs.py" .
sha256sum -c input.sha256
~~~

The collector selects tests under the translator's test directory that import
Rust_Base_Setup directly. It qualifies the parent import in the copies and
exports the two duplicate example names in a separate session. Each Cargo
manifest yields a Stage 1 package and a Stage 2 package. The optimizer and both
Rust library checks must succeed. The file named sources records input theory
hashes. Record the optimizer's frontend revision separately when comparing
the stock and regenerated parsers.

The optimizer built with the regenerated parser also emits 13 additional
borrowed functions in this corpus. Exercise these directly in a fresh
directory, using the corpus produced with that optimizer.

~~~sh
python3 "$here/borrowed.py" /absolute/path/to/regenerated/crates suite
python3 "$validation/native.py" suite
cp "$here/Compare_Library.thy" .
isabelle process -l RustLight_Semantics -o quick_and_dirty=false -d "$translator" -d "$ast/theories" -T Compare_Library
python3 "$validation/report.py" .
python3 "$here/pairs.py" .
~~~

## Reading the evidence

* In inspect.tsv, # rows are modules. Roundtrip compares the full AST and
  symbol table after printing and parsing. The parser lowers generated
  while-let loops to loop and if-let, and the generated string abort to a
  panic with a payload. Typed tuple-variant patterns use the scrutinee's
  instantiation. Expression paths keep their explicit type witnesses.
  This assumes rustc-checked inputs. It does not certify equivalence of
  arbitrary textual rewrites.
* The library configuration disables only a complete file containing one
  conditional test module. The module path remains visible. The strict
  parser and validate_batch remain available. Run assertions.py separately
  for the original test-enabled Rust programs.
* A % row checks an impl head, including marker traits. An @ row checks a
  method. Other rows check ordinary functions. Each definition is checked
  with distinct rigid parameter types and the bounds declared in its scope.
  A local function has its own parameters and cannot capture outer variables.
* The instance probe tries bool, closed ADTs, and instantiated impl receiver
  types. All parameters receive the same candidate. It stops at the first
  admissible signature, even if the body then fails. A no witness result
  records a checked definition without a sampled concrete instance.
  This finite search cannot establish that no such instance exists.
* cases.py adds scalar entry points only to copies. The hof2 test repeatedly
  calls the closure and its clone. Stage 1 explicitly clones f into f_cap,
  while Stage 2 captures f directly. The abort cases cover an empty message,
  a constructed message and a returned function. The comparison uses the
  same eval_fuel functions as other RustLight calls. Normal returns require
  all slots and cells to be dead. Panic observations do not test unwinding
  or compare message text. Fuel exhaustion and stuck results fail the run.

This checks RustLight against rustc on each generated program. Agreement
does not prove that the translator preserved the Isabelle source semantics.
