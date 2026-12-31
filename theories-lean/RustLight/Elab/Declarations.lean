import RustLight.Elab.Coerce
import RustLight.Elab.Discriminants

/-!
# Declarations

Isabelle does not have this file. A body is refused if a declaration that it uses is
wrong by itself. What is not used is not looked at.
-/

namespace RustLight

/-! ## Unions -/

mutual

/-- Nothing happens when a value of the type is dropped, for whatever its type parameters
are: it is `Copy`, a `&mut`, a `ManuallyDrop`, or made of these. -/
def never_dropped (ge : Genv) : Ty → Bool
  | .TyRef _ _ _ | .TyLib .ManuallyDrop _ => true
  | .TyTuple ts => all_never_dropped ge ts
  | .TyArray t _ => never_dropped ge t
  | t => copyable ge t

def all_never_dropped (ge : Genv) : List Ty → Bool
  | [] => true
  | t :: ts => never_dropped ge t && all_never_dropped ge ts

end

/-- What is wrong with the declaration of the union `p`. -/
def union_error (ge : Genv) (p : PathId) : Option String := do
  let .IUnion attrs _ _ gs ws fs ← ge.adt_table.lookup p | none
  let m := p.dropLast
  let theta := (formal_ids gs).map fun v => (v, opaque_type ge.symbols v)
  let ge := { ge with
    self_type := none
    assumed := with_supertraits ge ge.trait_table.length (bounds_assumed ge m theta none gs ws) }
  let derived := attrs.flatMap fun a => match a with
    | .Derive ds => ds
    | _ => []
  if (field_types fs).isEmpty then some "unions cannot have zero fields"
  else if (field_types fs).any fun t => (type_at ge m theta none t).any (!never_dropped ge ·) then
    some "E0740: a field of a union is neither `Copy` nor a `ManuallyDrop`"
  else if derived.any [Derive.DPartialEq, .DEq, .DPartialOrd, .DOrd, .DHash, .DDefault, .DDebug].contains then some "this trait cannot be derived for unions"
  else if derived.contains .DClone && !derived.contains .DCopy && !written_impl ge ["marker", "Copy"] p then
    some "E0277: a union with `derive(Clone)` is not `Copy`"
  else none

/-! ## `repr` -/

/-- A struct or union in the type of a field has `repr(align(..))`, possibly further
inside. The fuel is for the types in types. -/
def contains_align (ge : Genv) : Nat → PathId → Bool
  | 0, _ => false
  | k + 1, p => (repr_of ge p).align.isSome || match ge.adt_table.lookup p with
    | some (.IStruct _ _ _ _ _ fs) | some (.IUnion _ _ _ _ _ fs) => (field_types fs).any fun t => match t with
      | .TyAdt q _ => (lookup_item ge ge.adt_table p.dropLast q.written_path).any (contains_align ge k)
      | _ => false
    | _ => false

/-- What is wrong with the attributes `#[repr(..)]` of `p`. -/
def repr_error (ge : Genv) (p : PathId) : Option String := do
  let item ← ge.adt_table.lookup p
  let hints := repr_hints ge p
  let r := repr_of ge p
  let (union, variants) := match item with
    | .IUnion _ _ _ _ _ _ => (true, none)
    | .IEnum _ _ _ _ _ vs => (false, some vs)
    | _ => (false, none)
  let sizes := hints.filterMap fun h => match h with
    | .ReprPacked n | .ReprAlign n => some n
    | _ => none
  let packed := hints.filter fun h => match h with
    | .ReprPacked _ => true
    | _ => false
  let kinds := hints.filter fun h => match h with
    | .ReprC | .ReprInt _ => true
    | _ => false
  let ints := hints.filter fun h => match h with
    | .ReprInt _ => true
    | _ => false
  let fieldless := variants.any (·.all (·.2 == .FUnit))
  if hints.isEmpty then none
  else if sizes.any fun n => !(List.range 30).any (2 ^ · == n) then some "E0589: the size in `repr` is not a power of two up to 2^29"
  else if r.int.isSome && variants.isNone then some "E0517: `repr` with an integer type is only for enums"
  else if r.packed.isSome && variants.isSome then some "E0517: `repr(packed)` is only for structs and unions"
  else if variants.any (·.isEmpty) then some "E0084: `repr` of an enum without variants"
  else if r.transparent && hints.length > 1 then some "E0692: `repr(transparent)` with something else"
  else if r.transparent && union then some "E0658: transparent unions are unstable"
  else if ints.length > 1 || (hints.contains .ReprRust && !kinds.isEmpty) || (r.c && r.int.isSome && fieldless) then
    some "E0566: conflicting hints in `repr`"
  else if r.packed.isSome && r.align.isSome then some "E0587: `repr` with both `packed` and `align`"
  else if packed.eraseDups.length > 1 then some "E0634: `repr` with two sizes for `packed`"
  else if r.packed.isSome && contains_align ge ge.adt_table.length p then some "E0588: a packed type contains one with `repr(align)`"
  else none

/-! ## Discriminants -/

/-- What is wrong with the discriminants of the enum `p`. -/
def enum_error (ge : Genv) (p : PathId) : Option String := do
  let .IEnum _ _ _ _ _ vs ← ge.adt_table.lookup p | none
  let written := (ge.enum_values.lookup p).getD []
  let ds := known_discriminants ge p
  if !written.isEmpty && (repr_of ge p).int.isNone && vs.any (·.2 != .FUnit) then
    some "E0732: discriminants for variants with fields need `repr` with an integer type"
  else match ds.find? fun (_, d) => d.isNone with
    | some (n, _) => some s!"the discriminant of `{symbol_name ge.symbols n}` is not supported"
    | none =>
      if ds.any fun (_, d) => !d.any (int_in_range (discriminant_type ge p)) then some "E0370: a discriminant overflows"
      else if !distinct (ds.map (·.2)) then some "E0081: two variants have the same discriminant"
      else none

/-! ## Implementations -/

/-- What is wrong with the names in `impl tr for head`, which has the functions and constants
`fns`, and with the types of its constants. -/
def impl_items_error (ge : Genv) (tr : TraitId) (m : PathId) (gs : List Gparam) (head : Ty) (sigs : List FnSig)
    (defaults fns : List FnDecl) : Option String :=
  let shown := fun (n : SymId) => symbol_name ge.symbols n
  let has := fun (n : SymId) => (fns ++ defaults).any (function_name · == n)
  let theta := (formal_ids gs).map fun v => (v, opaque_type ge.symbols v)
  let self := type_at ge m theta none head
  let kind := fns.findSome? fun f =>
    let n := function_name f
    let is_value := f.sig.is_value
    match sigs.find? (·.name == n) with
    | none => some (if is_value then s!"E0438: the constant `{shown n}` is not a member of the trait"
        else s!"E0407: the method `{shown n}` is not a member of the trait")
    | some sig =>
      if sig.is_value != is_value then some (if is_value then s!"E0323: `{shown n}` is a constant, but not in the trait"
        else s!"E0324: `{shown n}` is a method, but not in the trait")
      else if is_value && sig.ret.bind (type_at ge tr.dropLast [] self) != f.sig.ret.bind (type_at ge m theta self) then
        some s!"E0326: the constant `{shown n}` has another type than in the trait"
      else none
  kind.orElse fun _ => (sigs.find? (!has ·.name)).map fun sig => s!"E0046: `{shown sig.name}` is not implemented"

/-- What is wrong with an implementation of a trait: what is `unsafe` in one of them is so
in the other. -/
def impl_error (ge : Genv) : PathId × Item → Option String
  | (m, .IImpl attrs gs (some name) head _ fns) => do
    let tr ← lookup_item ge ge.trait_table m name
    let .ITrait of_trait _ _ _ _ _ sigs defaults ← ge.trait_table.lookup tr | none
    if let some why := impl_items_error ge tr m gs head sigs defaults fns then return why
    let needed := of_trait.contains .Unsafe || [["marker", "Send"], ["marker", "Sync"]].any (std_path ge · == some tr)
    let shown := symbol_name ge.symbols (tr.getLastD 0)
    if needed && !attrs.contains .Unsafe then some s!"E0200: the trait `{shown}` requires an `unsafe impl` declaration"
    else if !needed && attrs.contains .Unsafe then some s!"E0199: implementing the trait `{shown}` is not unsafe"
    else fns.findSome? fun f => do
      let sig ← sigs.find? (·.name == function_name f)
      if sig.is_unsafe != f.sig.is_unsafe then
        some s!"E0053: the method `{symbol_name ge.symbols sig.name}` is `unsafe` only in the trait or in the implementation"
      else if sig.abi != f.sig.abi then
        some s!"E0053: the method `{symbol_name ge.symbols sig.name}` has another calling convention than in the trait"
      else
        let impls := fun (s : FnSig) => (formal_ids s.gparams).map (names_impl ge.symbols)
        let (a, b) := (impls sig, impls f.sig)
        if a.length == b.length && a != b then
          some s!"E0643: a parameter of the method `{symbol_name ge.symbols sig.name}` has an `impl` type only in the trait or in the implementation"
        else none
  | _ => none

/-- The implementations in the crate for the types `ps`, and those of the methods that the
body calls. -/
def used_impls (ge : Genv) (ps : List PathId) (b : Blk) : List (PathId × Item) :=
  let own := ge.impl_table.filter fun (m, _) => (std_path ge []).all (!·.isPrefixOf m)
  let called := (fold_blk (fun e parts => (match e.kind with
    | .ETraitCall tr t _ _ _ => [(tr, t)]
    | _ => []) ++ parts.flatten) b).flatten
  own.filter fun (m, i) => match i with
    | .IImpl _ _ _ t _ _ => (impl_owner ge m t).any ps.contains || called.any fun (tr, u) => (match_impl ge tr u (m, i)).isSome
    | _ => false

/-- `p` has an `impl Iterator` and besides it a function with the name of one there. -/
def iterator_error (ge : Genv) (p : PathId) : Option String :=
  let names := (ge.iterators.filter (·.dropLast == p)).map last_name
  if names.any fun n => (ge.fn_table.filter (·.1 == p ++ [n])).length > 1 then
    some "an `impl Iterator` besides a function of the type with the same name is not supported"
  else none

/-! ## Uses -/

/-- The types `todo`, those in their fields, and so on, and `seen`. -/
def types_within (ge : Genv) : Nat → List PathId → List PathId → List PathId
  | 0, seen, _ | _, seen, [] => seen
  | k + 1, seen, p :: todo =>
    if seen.contains p then types_within ge k seen todo
    else
      let fields := (ge.ctor_table.filter (·.2.1 == p)).flatMap fun (_, _, fs) => field_types fs
      let inside := (fields.flatMap type_paths).filterMap fun (q, _) => adt_owner (ge.alias_table.length + 1) ge p.dropLast q
      types_within ge k (p :: seen) (inside ++ todo)

/-- What is wrong with the lengths of the arrays in the fields of `p`. -/
def field_length_error (ge : Genv) (p : PathId) : Option String :=
  let names := formal_ids (((ge.adt_table.lookup p).map adt_formals).getD [])
  ((ge.ctor_table.filter (·.2.1 == p)).flatMap fun (_, _, fs) => field_types fs).findSome? (length_error ge p.dropLast names)

/-- The structs, enums and unions in the types of the expressions of a body, and those that
are arguments of functions of the library. -/
def used_types (ge : Genv) (b : Blk) : List PathId :=
  let join := fun (ps qs : List PathId) => ps ++ qs.filter (!ps.contains ·)
  (fold_blk (fun e parts =>
    let types := (typeof_expr e).toList ++ match e.kind with
      | .EOffsetOf t _ => [t]
      | .EBuiltin _ ts _ => ts
      | _ => []
    let here := (types.flatMap type_paths).map (·.1)
    parts.foldl join (here.filter (has_key ge.adt_table)).eraseDups) b).foldl join []

/-- What is wrong with a declaration that the body uses. -/
def declaration_error (ge : Genv) (b : Blk) : Option String :=
  let types := used_types ge b
  ((types_within ge 10000 [] types).findSome? (field_length_error ge)).orElse fun _ =>
  (types.findSome? fun p => (((repr_error ge p).orElse fun _ => enum_error ge p).orElse fun _ =>
    union_error ge p).orElse fun _ => iterator_error ge p).orElse fun _ =>
  (used_impls ge types b).findSome? (impl_error ge)

end RustLight
