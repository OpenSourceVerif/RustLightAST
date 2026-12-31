import RustLight.Library.Prelude

/-!
# `derive`

Isabelle does not have this file. The implementations of `PartialEq`, `Eq`, `PartialOrd`, `Ord` and `Default`
that rustc writes for the attribute are written here as items, which are then treated like those of
the program. `Hash` and `Debug` have no meaning here; `Clone` and `Copy` are in `Elab/Types.lean`.
-/

namespace RustLight

/-- The variables for the fields of a variant, which no source can name. -/
def field_names : List String := (List.range 32).map fun i => s!"field {i}"
def other_names : List String := (List.range 32).map fun i => s!"other {i}"

def derive_names : List String := field_names ++ other_names ++ ["order"]

def item_attrs : Item → List Attr
  | .IStruct attrs _ _ _ _ _ | .IUnion attrs _ _ _ _ _ | .IEnum attrs _ _ _ _ _ => attrs
  | _ => []

def is_derived (d : Derive) (i : Item) : Bool := (item_attrs i).any fun a => match a with
  | .Derive ds => ds.contains d
  | _ => false

def is_packed (i : Item) : Bool := (item_attrs i).any fun a => match a with
  | .Repr hints => hints.any (· matches .ReprPacked _)
  | _ => false

/-- `impl<T: tr> tr for S<T> { fns }`, for the struct or enum `n`. -/
def derived_impl (tr : PathId) (n : SymId) (gs : List Gparam) (ws : List Wpred) (fns : List FnDecl) : Item :=
  let named := fun v => Ty.TyAdt (source_path [v]) []
  let args := gs.map fun g => match g with
    | .GPType v _ | .GPConst v => named v
    | .GPLifetime l => .TyLifetime l
  let gs := gs.map fun g => match g with
    | .GPType v bs => .GPType v (bs ++ [.BTrait tr []])
    | g => g
  .IImpl [] gs (some tr) (.TyAdt (source_path [n]) args) ws fns

/-- The variants of a struct or an enum: how a pattern for one is written, and its fields. -/
def variants_of : Item → Option (SymId × List Gparam × List Wpred × List (PathId × Fields))
  | .IStruct _ _ n gs ws fs => some (n, gs, ws, [([n], fs)])
  | .IEnum _ _ n gs ws vs => some (n, gs, ws, vs.map fun (v, fs) => ([n, v], fs))
  | _ => none

def Fields.count : Fields → Nat
  | .FUnit => 0
  | .FTuple fs => fs.length
  | .FNamed fs => fs.length

/-- The pattern of a variant with the names `xs` for its fields. -/
def variant_pattern (p : PathId) (xs : List SymId) : Fields → Pat
  | .FUnit => .PCtor (source_path p) none
  | .FTuple fs => .PCtor (source_path p) (some ((xs.take fs.length).map .PRawIdent))
  | .FNamed fs => .PStruct (source_path p) ((fs.map (·.2.1)).zip (xs.map .PRawIdent)) false

def bare_expr (k : EKind) : Expr := .mk k none
def raw_var (x : SymId) : Expr := bare_expr (.EVar (.Raw x))

/-- `fn name(&self, other: &Self) -> ret` for a struct or an enum: `all` is what the function says of
the same fields of `self` and `other`, given as references, and `differ` its value if the variants are not
the same. -/
def derived_comparison (tab : Symtab) (trait name : String) (ret : Ty) (i : Item)
    (all : List (Expr × Expr) → Option Expr) (differ : Expr) : Option Item := do
  let (n, gs, ws, variants) ← variants_of i
  let sym := symbol tab
  let (self, other) := (← sym "self", ← sym "other")
  let xs ← field_names.mapM sym
  let ys ← other_names.mapM sym
  let body ← match i with
    | .IStruct _ _ _ _ _ fs =>
      let members : List Member := match fs with
        | .FUnit => []
        | .FTuple fs => (List.range fs.length).map .TupleIdx
        | .FNamed fs => fs.map (.NamedField ·.2.1)
      -- A field of a packed struct is copied, as there is no reference to it.
      let field := fun x f =>
        let e := bare_expr (.EField (raw_var x) f)
        bare_expr (.EBorrow .Shared (if is_packed i then bare_expr (.EBlock (.mk [] (some e))) else e))
      all (members.map fun f => (field self f, field other f))
    | _ =>
      if variants.isEmpty then all []
      else if variants.any fun (_, fs) => xs.length < fs.count then none
      else do
        let arms ← variants.mapM fun (p, fs) => do
          let same ← all (((xs.zip ys).take fs.count).map fun (x, y) => (raw_var x, raw_var y))
          let rest := if variants.length = 1 then [] else [Arm.mk .PWild none differ]
          return Arm.mk (variant_pattern p xs fs) none
            (bare_expr (.EMatch (raw_var other) (.mk (variant_pattern p ys fs) none same :: rest)))
        some (bare_expr (.EMatch (raw_var self) arms))
  let sig : FnSig := {
    name := ← sym name, gparams := [], preds := [], ret := some ret
    args := [(.PRawIdent self, .TyRef none .Shared .TySelf), (.PRawIdent other, .TyRef none .Shared .TySelf)] }
  return derived_impl (← ["", "std", "cmp", trait].mapM sym) n gs ws [.mk [] .Priv sig (.mk [] (some body))]

/-- The variants are the same, and then the fields one after the other. -/
def derived_eq (tab : Symtab) (i : Item) : Option Item :=
  let bool := fun b => bare_expr (.ELit (.LBool b))
  let equal := fun (x, y) => bare_expr (.EBinOp .OpEq (bare_expr (.EUnOp .OpDeref x)) (bare_expr (.EUnOp .OpDeref y)))
  let all := fun (es : List (Expr × Expr)) => some (match es.map equal with
    | [] => bool true
    | e :: es => es.foldl (fun a b => bare_expr (.EBinOp .OpAnd a b)) e)
  derived_comparison tab "PartialEq" "eq" .TyBool i all (bool false)

/-- `PartialOrd` if it is `partly`, else `Ord`: the first fields that are not equal decide, or else the numbers of
the variants. -/
def derived_order (partly : Bool) (tab : Symtab) (i : Item) : Option Item := do
  let path := fun (names : List String) => (("" :: "std" :: names).mapM (symbol tab)).map source_path
  let ordering := Ty.TyAdt (← path ["cmp", "Ordering"]) []
  let option ← path ["option", "Option"]
  let some_ ← path ["option", "Option", "Some"]
  let equal ← path ["cmp", "Ordering", "Equal"]
  let order ← symbol tab "order"
  let (trait, name) := if partly then ("PartialOrd", "partial_cmp") else ("Ord", "cmp")
  let call := fun f es => bare_expr (.ECall (bare_expr (.EPath f [])) [] es)
  let compare ← path ["cmp", trait, name]
  let number ← path ["intrinsics", "variant_of"]
  let same := bare_expr (.EPath equal [])
  let chain := fun (es : List (Expr × Expr)) => match es.reverse with
    | [] => some (if partly then call some_ [same] else same)
    | (x, y) :: before => some (before.foldl (fun rest (x, y) =>
        let ends := Pat.PCtor equal none
        bare_expr (.EMatch (call compare [x, y]) [.mk (if partly then .PCtor some_ (some [ends]) else ends) none rest,
          .mk (.PRawIdent order) none (raw_var order)])) (call compare [x, y]))
  let numbers := [← symbol tab "self", ← symbol tab "other"].map fun x =>
    bare_expr (.EBorrow .Shared (call number [raw_var x]))
  let ret := if partly then Ty.TyAdt option [ordering] else ordering
  derived_comparison tab trait name ret i chain
    (call compare numbers)

/-- `fn default() -> Self` of a struct -/
def derived_default (tab : Symtab) (i : Item) : Option Item := do
  let .IStruct _ _ n gs ws fs := i | none
  let tr ← ["", "std", "default", "Default"].mapM (symbol tab)
  let name ← symbol tab "default"
  let value := fun t => bare_expr (.ETraitCall tr t name [] [])
  let path := source_path [n]
  let body := bare_expr (match fs with
    | .FUnit => .EPath path []
    | .FTuple fs => .ECall (bare_expr (.EPath path [])) [] (fs.map (value ·.2))
    | .FNamed fs => .EStruct path [] (fs.map fun (_, f, t) => (f, value t)))
  let sig : FnSig := { name, gparams := [], preds := [], ret := some .TySelf, args := [] }
  return derived_impl tr n gs ws [.mk [] .Priv sig (.mk [] (some body))]

/-- `impl Eq for Self {}` -/
def derived_total (tab : Symtab) (i : Item) : Option Item := do
  let (n, gs, ws, _) ← variants_of i
  return derived_impl (← ["", "std", "cmp", "Eq"].mapM (symbol tab)) n gs ws []

/-- The numbers of the variants grow with their places, so that these can be compared instead. -/
def in_order (variants : List SymId) (values : List (SymId × Expr)) : Bool :=
  let number := fun (e : Expr) => match e.kind with
    | .ELit (.LInt n _) => some n
    | .EUnOp .OpNeg (.mk (.ELit (.LInt n _)) _) => some (-n)
    | _ => none
  (variants.foldl (fun last v => do
    let last ← last
    match values.lookup v with
    | none => some (some ((last.map (· + 1)).getD 0))
    | some e => do
      let n ← number e
      if last.all (· < n) then some (some n) else none) (some (none : Option Int))).isSome

/-- The items with the implementations that they derive. -/
def with_derived (tab : Symtab) (items : List (PathId × Item)) : List (PathId × Item) :=
  let ordered : PathId → Item → Bool := fun m i => match i with
    | .IEnum _ _ n _ _ vs => items.all fun (m', j) => match j with
      | .IDiscriminants values (.IEnum _ _ n' _ _ _) => m != m' || n != n' || in_order (vs.map (·.1)) values
      | _ => true
    | _ => true
  let made : List (Derive × (Symtab → Item → Option Item)) :=
    [(.DPartialEq, derived_eq), (.DEq, derived_total), (.DDefault, derived_default)]
  let orders : List (Derive × (Symtab → Item → Option Item)) :=
    [(.DPartialOrd, derived_order true), (.DOrd, derived_order false)]
  items ++ items.flatMap fun (m, i) =>
    (made ++ if ordered m i then orders else []).filterMap fun (d, make) =>
      if is_derived d i then (make tab i).map (m, ·) else none

end RustLight
