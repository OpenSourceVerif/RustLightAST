import RustLight.Elab.Coerce
import RustLight.Semantics.Layout

/-!
# Lengths from sizes

`const N: usize = size_of::<S>();` and `[u8; size_of::<S>()]`. The size of a type needs the
lengths of the arrays in it, which may be sizes themselves: `Genv.size_at` gives the sizes to
`Elab/Constants.lean`.
-/

namespace RustLight

/-- The size and the alignment of the type `t` that is written in a module. `below` is for
the sizes that this one depends on, as many levels down as the first number says. -/
def size_in (ge : Genv) (below : Except String (Nat × Nat)) : Nat → PathId → Ty → Except String (Nat × Nat)
  | 0, _, _ => below
  | k + 1, m, t =>
    let ge := { ge with size_at := size_in ge below k, late_types := true, const_params := [] }
    match type_at ge m [] none t with
    | none => .error (type_error ge m [] t)
    | some u => match layout ge u with
      | some l => .ok (l.size, l.align)
      | none => .error s!"the size of {show_ty u} is not known"

/-- The size and the alignment of a type. If they cannot be told, but could if a type a few
levels down had some size, then the type depends on itself. -/
def written_size (ge : Genv) (m : PathId) (t : Ty) : Except String (Nat × Nat) :=
  match size_in ge (.error CONST_CYCLE) (ge.adt_table.length + ge.const_table.length + 1) m t with
  | .ok l => .ok l
  | .error why => .error (if (size_in ge (.ok (1, 1)) 3 m t).isOk then CONST_CYCLE else why)

/-- The type with numbers for the lengths that do not use the parameters `names`. -/
def settle_lengths (ge : Genv) (m : PathId) (names : List TyvarId) : Nat → Ty → Ty
  | 0, t => t
  | k + 1, t => replace_types (fun t => match t with
      | .TyArrayOf u n =>
        if (match n with
          | .TyAdt ⟨[v], _⟩ [] => names.contains v
          | _ => false) then none
        else match const_length ge m n with
          | .ok n => some (.TyArray (settle_lengths ge m names k u) n)
          | .error _ => none
      | _ => none) t

def settle_fields (settle : Ty → Ty) : Fields → Fields
  | .FUnit => .FUnit
  | .FTuple fs => .FTuple (fs.map fun (v, t) => (v, settle t))
  | .FNamed fs => .FNamed (fs.map fun (v, n, t) => (v, n, settle t))

/-- The environment that knows the sizes of types. The lengths in the fields of types are
computed once. -/
def with_sizes (ge : Genv) : Genv :=
  let ge := { ge with size_at := written_size ge }
  { ge with ctor_table := ge.ctor_table.map fun (p, adt, fs) =>
      let names := formal_ids (((ge.adt_table.lookup adt).map adt_formals).getD [])
      (p, adt, settle_fields (fun t => settle_lengths ge adt.dropLast names (ty_size t) t) fs) }

end RustLight
