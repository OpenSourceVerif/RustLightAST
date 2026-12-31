import RustLight.Elab.Typing

/-!
# Discriminants

Isabelle does not have this file. The numbers of the variants of an enum: those that are
written, `enum E { A = 3, B }`, and those that follow from them.
-/

namespace RustLight

/-- The discriminants of the enum `p` in the order of its variants, `none` for one that is
not known. -/
def known_discriminants (ge : Genv) (p : PathId) : List (SymId × Option Int) :=
  match ge.adt_table.lookup p with
  | some (.IEnum _ _ _ _ _ vs) =>
    let written := (ge.enum_values.lookup p).getD []
    number_variants vs fun n => (written.lookup n).map fun e =>
      (const_int ge p.dropLast (discriminant_type ge p) e).toOption
  | _ => []

/-- The discriminants of the enum `p` in the order of its variants. One that is not known,
which `enum_error` refuses, counts as 0. -/
def discriminants (ge : Genv) (p : PathId) : List (SymId × Int) :=
  (known_discriminants ge p).map fun (n, d) => (n, d.getD 0)

end RustLight
