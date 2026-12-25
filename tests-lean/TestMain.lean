import RustLightTests

/-!
`rltest integers` prints the table of the integer operators; `rltest elab FILE`
and `rltest resolve FILE` print the name, the expected and the found verdict of
the crates in FILE. `rltest print FILE` prints the source as the printer writes it,
and `rltest trips FILE..` says for each file whether that is read as the same tree.
-/

open RustLight.Tests

def main (args : List String) : IO UInt32 := do
  match args with
  | ["integers"] => do
    let out ← IO.getStdout
    for l in Integers.lines do out.putStrLn l
    return 0
  | ["print", file] => do
    IO.println (Print.round_trip (← IO.FS.readBinFile file).toList).1
    return 0
  | "trips" :: files => do
    for file in files do
      IO.println s!"{file}\t{(Print.round_trip (← IO.FS.readBinFile file).toList).2.name}"
    return 0
  | [mode, file] => do
    for (name, expected, found) in Elab.rows (mode == "resolve") (← IO.FS.readFile file) do
      IO.println s!"{name}\t{expected}\t{found}"
    return 0
  | _ => do
    IO.eprintln "usage: rltest integers | rltest elab|resolve|print FILE | rltest trips FILE.."
    return 2
