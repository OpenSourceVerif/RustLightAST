import RustLight.Semantics.Run

/-!
    rustlight [--no-borrow-check] FILE.rs|DIRECTORY [FUNCTION...]

runs functions of a crate and prints the outcome of each: its name, a tab, and
its value, its panic, or why it was not run. Without names it runs every
function at the root of the crate that takes no arguments. `--no-borrow-check`
runs also what the borrow checker rejects.

A crate is one file, or all `.rs` files of a directory, or of its `src`. As in
`Rust_Import`, the path of a file is the path of its module, and `lib.rs` or
`main.rs` is the root.
-/

open RustSource System

/-- The path of the module in the file `path`, relative to the directory of the
crate and without its extension. -/
def module_path (parts : List String) (root : String) : List String :=
  if parts == [root] then [] else if parts.getLast? == some "mod" then parts.dropLast else parts

/-- The files of a crate, each with the path of its module. -/
def crate_files (path : FilePath) : IO (List (List Bytes × Bytes)) := do
  let read (file : FilePath) := return (← IO.FS.readBinFile file).toList
  if !(← path.isDir) then return [([], ← read path)]
  let dir := if ← (path / "src").isDir then path / "src" else path
  let root := if ← (dir / "lib.rs").pathExists then "lib" else "main"
  let files := (← dir.walkDir).filter (·.extension == some "rs")
  files.toList.mapM fun file => do
    let parts := (file.withExtension "").components.drop dir.components.length
    return ((module_path parts root).map (·.toUTF8.toList), ← read file)

def main (args : List String) : IO UInt32 := do
  let (options, args) := args.partition (· == "--no-borrow-check")
  let path :: names := args
    | IO.eprintln "usage: rustlight [--no-borrow-check] FILE.rs|DIRECTORY [FUNCTION...]"; return 2
  let some ge := load_crate (← crate_files path)
    | IO.println "*\trefused (parse)"; return 1
  for p in entry_points ge do
    let name := show_path ge p
    if names.isEmpty || names.contains name then
      IO.println s!"{name}\t{(run_function 1000000 ge p options.isEmpty).show (symbol_name ge.symbols)}"
  return 0
