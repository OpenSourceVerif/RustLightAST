import RustLight.Frontend.Parser
import RustLight.Elab.CheckInstance

/-!
# The verdicts of the resolver and the elaborator

on the cases of `experiments/elab_diff_test`. A file has many crates; each
starts with a line `=== name | verdict of rustc | verdict of RustLight`.
-/

namespace RustLight.Tests.Elab

open RustSource

/-- Why the crate is not accepted. -/
def reject (resolve_only : Bool) (text : String) : Except String Unit := do
  let some crate := parse_crate [([], text.toUTF8.toList)] | throw "parse"
  let crate ← resolve_crate (build_genv crate) crate
  unless resolve_only do discard <| elaborate_crate (build_genv crate) crate

/-- Name, expected verdict and verdict of each case. -/
def rows (resolve_only : Bool) (file : String) : List (String × String × String) :=
  ((file.splitOn "\n=== ").drop 1).filterMap fun part =>
    let lines := part.splitOn "\n"
    match (lines.headD "").splitOn " | " with
    | [name, _, expected] =>
      let found := match reject resolve_only ("\n".intercalate lines.tail) with
        | .ok () => "ACCEPT"
        | .error _ => "REJECT"
      some (name, expected.trimAscii.toString, found)
    | _ => none

end RustLight.Tests.Elab
