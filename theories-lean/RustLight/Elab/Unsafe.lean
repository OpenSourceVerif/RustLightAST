import RustLight.Elab.Instances

/-!
# What needs `unsafe`

Isabelle does not have this file. An elaborated body is refused with E0133 if it
dereferences a raw pointer, uses a `static mut`, or calls an unsafe function of the
library or of a trait, outside of an `unsafe` block. A call of an `unsafe fn` of the
crate is refused where it is typed (`call_i`).
-/

namespace RustSource

/-- What is wrong with an expression, given whether it is in an `unsafe` block.
`place`: the same if only its address is taken, by `&raw`. -/
structure UnsafeUse where
  value : Bool → Option String
  place : Bool → Option String

def unsafe_use (ge : Genv) (e : Expr) : Option String :=
  let why := fun (needs : Bool) what => if needs then some s!"E0133: {what} needs an `unsafe` block" else none
  match e.kind with
  | .EUnOp .OpDeref a => why (match typeof_expr a with
      | some (.TyPtr _ _) => true
      | _ => false) "dereference of a raw pointer"
  | .EPath p _ => why ((p.resolved_path.bind (List.lookup · ge.static_table)).any (·.1 == .Mut)) "use of a mutable static"
  | .EBuiltin f _ _ => why f.is_unsafe "call to unsafe function"
  | .ETraitCall tr _ n _ _ => why ((trait_signature ge tr n).any (·.is_unsafe)) "call to unsafe function"
  | _ => none

def unsafe_rule (ge : Genv) (e : Expr) (children : List UnsafeUse) : UnsafeUse :=
  let parts := fun inside => children.findSome? (·.value inside)
  let value := fun inside => match e.kind with
    | .EUnsafe _ => parts true
    | .EAddrOf _ _ => children.findSome? (·.place inside)
    | _ => if inside then none else (unsafe_use ge e).orElse fun _ => parts inside
  { value, place := match e.kind with
      | .EUnOp .OpDeref _ | .EPath _ _ => parts
      | _ => value }

/-- The first use in the body of a function that is not allowed there. -/
def unsafe_error (ge : Genv) (inside : Bool) (b : Blk) : Option String :=
  (fold_blk (unsafe_rule ge) b).findSome? (·.value inside)

end RustSource
