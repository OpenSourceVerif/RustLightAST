import RustLight.Elab.Instances

/-!
# What needs `unsafe`

Isabelle does not have this file. An elaborated body is refused with E0133 if it
dereferences a raw pointer, uses a `static mut`, reads a field of a union, or calls an
unsafe function of the library or of a trait, outside of an `unsafe` block. A call of an
`unsafe fn` of the crate is refused where it is typed (`call_i`).
-/

namespace RustLight

/-! ## Unions -/

/-- The struct, enum or union that a field is found in: that of the type, or of what a
reference or an owner of this type leads to. The flag says that it is the type itself. -/
def field_owner (t : Ty) (here : Bool := true) : Option (PathId × Bool) :=
  match t with
  | .TyAdt p _ => p.resolved_path.map (·, here)
  | .TyRef _ _ t | .TyBox t | .TyRc t => field_owner t false
  | _ => none

/-- `e` is a union, or a reference to one. The flag is that of `field_owner`. -/
def union_value (ge : Genv) (e : Expr) : Option Bool := do
  let (p, here) ← (typeof_expr e).bind field_owner
  if is_union ge p then some here else none

mutual

/-- The pattern reads a field of a union: only `_` does not. `inside`: it is the
pattern of such a field. -/
def reads_union (ge : Genv) (inside : Bool) : Pat → Bool
  | .PWild => false
  | .POr ps => any_reads_union ge inside ps
  | .PStruct p fs _ => inside || field_reads_union ge (p.resolved_path.any (is_union ge)) fs
  | .PAt _ _ p | .PRef _ p => inside || reads_union ge false p
  | .PTuple ps | .PCtor _ (some ps) => inside || any_reads_union ge false ps
  | .PSlice before _ after => inside || any_reads_union ge false before || any_reads_union ge false after
  | _ => inside

def any_reads_union (ge : Genv) (inside : Bool) : List Pat → Bool
  | [] => false
  | p :: ps => reads_union ge inside p || any_reads_union ge inside ps

def field_reads_union (ge : Genv) (inside : Bool) : List (SymId × Pat) → Bool
  | [] => false
  | (_, p) :: fs => reads_union ge inside p || field_reads_union ge inside fs

end

def let_patterns (b : Blk) : List Pat :=
  b.stmts.filterMap fun s => match s with
    | .SLet p _ _ => some p
    | _ => none

/-- The patterns that belong to the expression itself. -/
def own_patterns (e : Expr) : List Pat :=
  (own_blocks e).flatMap let_patterns ++ match e.kind with
    | .EMatch _ arms => arms.map fun | .mk p _ _ => p
    | .EIfLet p _ _ _ => [p]
    | .EIfLetChain cs _ _ => cs.filterMap (·.1)
    | .EClosure _ args _ _ => args.map (·.1)
    | _ => []

/-! ## The check -/

/-- What is wrong with an expression, given whether it is in an `unsafe` block.
`place`: the same if only its address is taken, by `&raw`; `target`: if it is assigned
to. -/
structure UnsafeUse where
  value : Bool → Option String
  place : Bool → Option String
  target : Bool → Option String

def needs_unsafe_block (what : String) : String := s!"E0133: {what} needs an `unsafe` block"

def UNION_READ : String := needs_unsafe_block "access to a union field"

/-- `unsafe fn(..)`, or a reference or an owner that leads to one -/
def unsafe_pointer : Ty → Bool
  | .TyFn k _ _ => k.unsf
  | .TyRef _ _ t | .TyBox t | .TyRc t => unsafe_pointer t
  | _ => false

def unsafe_use (ge : Genv) (e : Expr) : Option String :=
  let why := fun (needs : Bool) what => if needs then some (needs_unsafe_block what) else none
  if (own_patterns e).any (reads_union ge false) then some UNION_READ else
  match e.kind with
  | .EField a _ => if (union_value ge a).isSome then some UNION_READ else none
  | .EUnOp .OpDeref a => why (match typeof_expr a with
      | some (.TyPtr _ _) => true
      | _ => false) "dereference of a raw pointer"
  | .EPath p _ => why ((p.resolved_path.bind (List.lookup · ge.static_table)).any (·.1 == .Mut)) "use of a mutable static"
  | .EBuiltin f _ _ => why f.is_unsafe "call to unsafe function"
  | .ECall g _ _ => why ((typeof_expr g).any unsafe_pointer) "call to unsafe function"
  | .ETraitCall tr _ n _ _ => why ((trait_signature ge tr n).any (·.is_unsafe)) "call to unsafe function"
  | _ => none

def unsafe_rule (ge : Genv) (e : Expr) (children : List UnsafeUse) : UnsafeUse :=
  let parts := fun inside => children.findSome? (·.value inside)
  let value := fun inside => match e.kind with
    | .EUnsafe _ => parts true
    | .EAddrOf _ _ => children.findSome? (·.place inside)
    | .EAssign _ _ => if inside then none else match children with
      | [a, b] => (a.target inside).orElse fun _ => b.value inside
      | _ => none
    | _ => if inside then none else (unsafe_use ge e).orElse fun _ => parts inside
  { value
    place := match e.kind with
      | .EUnOp .OpDeref _ | .EPath _ _ => parts
      -- The address of a field of a union does not depend on what is there.
      | .EField a _ => match union_value ge a, a.kind with
        | some true, .EField b _ => if (union_value ge b).isSome then fun inside => children.findSome? (·.place inside) else parts
        | some _, _ => parts
        | none, _ => value
      | _ => value
    -- An assignment to a field of a union does not read it.
    target := match e.kind with
      | .EField a _ => match (typeof_expr a).bind field_owner with
        | some (_, false) => parts
        | _ => fun inside => children.findSome? (·.target inside)
      | _ => value }

/-- The first use in the body of a function with the patterns `args` for its parameters
that is not allowed there. -/
def unsafe_error (ge : Genv) (inside : Bool) (b : Blk) (args : List Pat := []) : Option String :=
  if !inside && (args ++ let_patterns b).any (reads_union ge false) then some UNION_READ
  else (fold_blk (unsafe_rule ge) b).findSome? (·.value inside)

end RustLight
