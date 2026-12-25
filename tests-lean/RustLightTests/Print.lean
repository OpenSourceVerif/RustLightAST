import RustLight.Frontend.Parser
import RustLight.Frontend.Printer

/-!
# Parser and printer

What is printed for a crate must be read again as the same tree.
-/

namespace RustLight.Tests.Print

open RustSource

inductive Verdict
  | same | unread | different | unreadable
  deriving Repr, BEq

def Verdict.name : Verdict → String
  | .same => "same"
  | .unread => "not parsed"
  | .different => "another tree"
  | .unreadable => "the printed text does not parse"

/-- The text that is printed for the source, and how it is read again. -/
def round_trip (source : Bytes) : String × Verdict :=
  match parse_crate [([], source)] with
  | none => ("", .unread)
  | some crate =>
    let printed := ((print_crate crate).map (·.2)).flatten
    let text := String.ofList (printed.map fun b => Char.ofNat b.toNat)
    match parse_text crate.symtab (source_chars printed) with
    | none => (text, .unreadable)
    | some (_, items) => (text, if items == crate.modules.flatMap (·.items) then .same else .different)

end RustLight.Tests.Print
