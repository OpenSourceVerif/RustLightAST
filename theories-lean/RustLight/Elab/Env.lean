import RustLight.Elab.Blocks
import RustLight.Library.Signatures
import RustLight.Library.Derive

/-!
# The tables of a crate and the lookup of paths

`theories/elab/RL_Env.thy`. A table is a list of entries, the first of which
counts.

Lean only: statics, the functions of generic implementations, the names around a
block, and the names of the standard library.
-/

namespace RustLight

abbrev PathTable (α : Type) := List (PathId × α)

/-! ## Callables -/

/-- The types of the type parameters. -/
abbrev TyContext := List (TyvarId × Ty)

mutual

/-- Two types that are the same get the same tree: without lifetimes, and
without the path as it was written. -/
def canon_ty : Ty → Ty
  | .TyRef _ m t => .TyRef none m (canon_ty t)
  | .TyBox t => .TyBox (canon_ty t)
  | .TyRc t => .TyRc (canon_ty t)
  | .TyPhantom t => .TyPhantom (canon_ty t)
  | .TySlice t => .TySlice (canon_ty t)
  | .TyArray t n => .TyArray (canon_ty t) n
  | .TyTuple ts => .TyTuple (canon_tys ts)
  | .TyDynFn ts t => .TyDynFn (canon_tys ts) (canon_ty t)
  | .TyFn u ts t => .TyFn u (canon_tys ts) (canon_ty t)
  | .TyPtr m t => .TyPtr m (canon_ty t)
  | .TyLib k t => .TyLib k (canon_ty t)
  | .TyAdt p ts => .TyAdt ⟨p.resolved_path.getD p.written_path, p.resolved_path⟩ (canon_tys ts)
  | .TyCode t => .TyCode (canon_ty t)
  | t => t

def canon_tys : List Ty → List Ty
  | [] => []
  | t :: ts => canon_ty t :: canon_tys ts

end

/-- A struct, an enum or a union, by its path and its type arguments. -/
structure AdtId where
  path : PathId
  args : List Ty := []
  deriving Repr, BEq, Inhabited

/-- The struct, enum or union that a type is. -/
def adt_of : Ty → Option AdtId
  | .TyAdt p ts => p.resolved_path.map (⟨·, canon_tys ts⟩)
  | _ => none

/-- A function: declared, or the method of an implementation. `blocks` are the
functions of the blocks around a function that is declared in one. The path of
a constructor stands for the function that applies it. -/
inductive FnKey
  | Fn (p : PathId) (ts : List Ty) (blocks : List (PathId × List (SymId × FnDecl)))
  | Method (tr : TraitId) (t : Ty) (n : SymId) (ts : List Ty)
  deriving Repr, BEq, Inhabited

/-- `RL_Values.closure_code`. `borrowed`: the captures that are references to
the captured place. `mode`: the body gets the closure by `&` or `&mut`, or takes
it (`none`). `copy`, `clone`: the closure is `Copy`, and `Clone`. `names`, `types`: the variables for
the captures, and the types of what is kept of them. -/
structure ClosureCode where
  module : PathId
  theta : TyContext
  self : Option Ty
  blocks : List (PathId × List (SymId × FnDecl))
  borrowed : List Nat
  mode : Option Mut
  copy : Bool
  clone : Bool := false
  names : List Nat := []
  types : List Ty := []
  params : List (Pat × Ty)
  body : Expr
  deriving Repr, BEq, Inhabited

/-- What a `TyCode` stands for. `Several`: functions in blocks that have the same path. -/
inductive CallableCode
  | Closure (code : ClosureCode)
  | Function (key : FnKey)
  | Several
  deriving Repr, BEq, Inhabited

/-! ## The tables -/

/-- The record `genv`. `ctor_table` gives for a constructor its type and its
fields; `block_functions` are the functions declared in the blocks around the
current place, innermost first; `late_types` says that types are left to the
instantiation of a function.

Lean only: `fn_impls` gives for a function of an `impl S` the parameters of the
`impl` and the type `S`; `enum_values` the discriminants of an enum that are written,
by the variant; `self_type` is the type `Self` at the current place; `assumed` are the
traits that the types have by the bounds of the current function; `deref_impls` are the
functions of `impl Deref` and `impl DerefMut`, `iterators` those of `impl Iterator`;
`callables` gives for a type with a bound
like `Fn(A) -> B` the name of the trait, and the type `dyn Fn(A) -> B`; `size_at` is the size
and the alignment of a type that is written in a module, or why it has none
(`Program/Lengths.lean`); `codes` are the functions and closures of a program that are values, by
the types in a `TyCode`. -/
structure Genv where
  symbols : Symtab
  adt_table : PathTable Item := []
  ctor_table : PathTable (PathId × Fields) := []
  fn_table : PathTable FnDecl := []
  fn_modules : PathTable PathId := []
  block_functions : List (PathId × List (SymId × FnDecl)) := []
  const_table : PathTable (Ty × Expr) := []
  static_table : PathTable (Mut × Ty × Expr) := []
  alias_table : PathTable Ty := []
  use_table : PathTable PathId := []
  glob_imports : List (PathId × PathId) := []
  impl_table : List (PathId × Item) := []
  trait_table : PathTable Item := []
  alias_params : PathTable (List Gparam) := []
  late_types : Bool := false
  fn_impls : PathTable (List Gparam × Ty) := []
  enum_values : PathTable (List (SymId × Expr)) := []
  self_type : Option Ty := none
  const_params : List (SymId × Nat) := []
  assumed : List (TraitId × Ty) := []
  deref_impls : List PathId := []
  iterators : List PathId := []
  callables : List (Ty × String × Ty) := []
  module_paths : List PathId := []
  loaded_modules : List PathId := []
  size_at : PathId → Ty → Except String (Nat × Nat) := fun _ _ => .error "the size of a type is not known here"
  codes : List (Ty × CallableCode) := []
  deriving Inhabited

/-- The callable that `TyCode u` stands for, if it is known already. -/
def Genv.code_of (ge : Genv) (u : Ty) : Option CallableCode := ge.codes.lookup (canon_ty u)

def function_name (f : FnDecl) : SymId := f.sig.name

def last_name (p : PathId) : SymId := p.getLastD 0

def symbol_name (tab : Symtab) (n : SymId) : String :=
  String.ofList (source_chars ((spelling tab n).getD []))

/-! ## Collecting the items -/

mutual

/-- The items of a module and of the modules in it, each with the path of its
module. -/
def flatten_item : Item → PathId → List (PathId × Item)
  | .IMod v n none, m => [(m, .IMod v n none)]
  | .IMod v n (some body), m => (m, .IMod v n none) :: flatten_items body (m ++ [n])
  | .IAttributed _ i, m => flatten_item i m
  | .IDiscriminants values i, m => (m, .IDiscriminants values i) :: flatten_item i m
  | .IModuleLints _ xs, m => flatten_items xs m
  | i, m => [(m, i)]

def flatten_items : List Item → PathId → List (PathId × Item)
  | [], _ => []
  | i :: is, m => flatten_item i m ++ flatten_items is m

end

mutual

/-- The names a `use` brings in; without a name, for a glob. -/
def import_entries : UseTree → PathId → List (Option SymId × PathId)
  | .UName n, p => [(some n, p ++ [n])]
  | .URename n r, p => [(some r, p ++ [n])]
  | .UGlob, p => [(none, p)]
  | .UPath n u, p => import_entries u (p ++ [n])
  | .UGroup us, p => imports_entries us p

def imports_entries : List UseTree → PathId → List (Option SymId × PathId)
  | [], _ => []
  | u :: us, p => import_entries u p ++ imports_entries us p

end

def register_item : PathId × Item → Genv → Genv
  | (m, .IFn f), ge => { ge with fn_table := (m ++ [function_name f], f) :: ge.fn_table }
  | (m, .IConst _ n t e), ge => { ge with const_table := (m ++ [n], t, e) :: ge.const_table }
  | (m, .IStatic _ _ mode n t e), ge => { ge with static_table := (m ++ [n], mode, t, e) :: ge.static_table }
  | (m, .IAlias _ n gs _ t), ge =>
    { ge with alias_table := (m ++ [n], t) :: ge.alias_table, alias_params := (m ++ [n], gs) :: ge.alias_params }
  | (m, .IStruct a v n g w fs), ge =>
    let p := m ++ [n]
    { ge with adt_table := (p, .IStruct a v n g w fs) :: ge.adt_table, ctor_table := (p, p, fs) :: ge.ctor_table }
  | (m, .IUnion a v n g w fs), ge =>
    let p := m ++ [n]
    { ge with adt_table := (p, .IUnion a v n g w fs) :: ge.adt_table, ctor_table := (p, p, fs) :: ge.ctor_table }
  | (m, .IEnum a v n g w vs), ge =>
    let p := m ++ [n]
    { ge with
      adt_table := (p, .IEnum a v n g w vs) :: ge.adt_table
      ctor_table := vs.map (fun (k, fs) => (p ++ [k], p, fs)) ++ ge.ctor_table }
  | (m, .IDiscriminants values (.IEnum _ _ n _ _ _)), ge =>
    { ge with enum_values := (m ++ [n], values) :: ge.enum_values }
  | (m, .IUse _ u), ge =>
    let es := (import_entries u []).map fun (n, p) =>
      -- `use a::{self}` is `use a`
      if n.isSome && symbol_name ge.symbols (last_name p) == "self" then
        (if n == some (last_name p) then p.dropLast.getLast? else n, p.dropLast) else (n, p)
    { ge with
      use_table := es.filterMap (fun (n, p) => n.map fun n => (m ++ [n], p)) ++ ge.use_table
      glob_imports := (es.filter (·.1.isNone)).map (fun (_, p) => (m, p)) ++ ge.glob_imports }
  | (m, .IMod _ n _), ge => { ge with module_paths := (m ++ [n]) :: ge.module_paths }
  | (m, .ITrait a v tr gs bs ws fs ds), ge =>
    { ge with trait_table := (m ++ tr, .ITrait a v tr gs bs ws fs ds) :: ge.trait_table }
  | _, ge => ge

def module_items (md : Module) : List (PathId × Item) := flatten_items md.items md.path

mutual

def inline_module_paths : Item → PathId → List PathId
  | .IMod _ n (some body), m => (m ++ [n]) :: inline_modules_paths body (m ++ [n])
  | .IAttributed _ i, m => inline_module_paths i m
  | .IModuleLints _ xs, m => inline_modules_paths xs m
  | _, _ => []

def inline_modules_paths : List Item → PathId → List PathId
  | [], _ => []
  | i :: is, m => inline_module_paths i m ++ inline_modules_paths is m

end

/-! ## Paths -/

/-- The name is that of the module for a block (`Elab/Blocks.lean`). -/
def names_block (tab : Symtab) (n : SymId) : Bool := tab.size + 1 < n

/-- The module, and if it is a block what is around it, up to a module of the source. -/
def modules_around (tab : Symtab) (m : PathId) : List PathId :=
  let blocks := (m.reverse.takeWhile (names_block tab)).length
  (List.range (blocks + 1)).map fun i => m.take (m.length - i)

/-- The module of the source that `m` is, or is a block in. -/
def source_module (tab : Symtab) (m : PathId) : PathId := (modules_around tab m).getLastD m

/-- The path from the root that `p`, written in module `m`, begins with:
`crate`, `self` and `super` are followed; `::` leads out of the crate. -/
def qualified_candidate (tab : Symtab) (m : PathId) : PathId → Option PathId
  | [] => some m
  | n :: ns => match symbol_name tab n with
    | "crate" => some ns
    | "" => none
    | "self" => some (m ++ ns)
    | "super" => if m.isEmpty then none else qualified_candidate tab (source_module tab m.dropLast) ns
    | _ => some (m ++ (n :: ns))

def qualified_start (tab : Symtab) (n : SymId) : Bool :=
  ["crate", "", "self", "super"].contains (symbol_name tab n)

def has_key {α} (table : PathTable α) (p : PathId) : Bool := (table.lookup p).isSome

/-! ## The names of the standard library

Lean only: the types and functions of `Library/Signatures.lean` and `Library/Prelude.lean`.
A name means one of them if the crate has nothing of that name. -/

def std_roots : List String := ["std", "core", "alloc"]

/-- The names that every module sees, with their paths in `std`. -/
def std_prelude : List (String × List String) :=
  [("Option", ["option", "Option"]), ("Some", ["option", "Option", "Some"]), ("None", ["option", "Option", "None"]),
   ("Result", ["result", "Result"]), ("Ok", ["result", "Result", "Ok"]), ("Err", ["result", "Result", "Err"]),
   ("Box", ["boxed", "Box"]), ("Vec", ["vec", "Vec"]), ("drop", ["mem", "drop"]), ("Drop", ["ops", "Drop"]),
   ("Clone", ["clone", "Clone"]), ("Copy", ["marker", "Copy"]), ("Send", ["marker", "Send"]),
   ("Sync", ["marker", "Sync"]), ("Unpin", ["marker", "Unpin"]), ("Default", ["default", "Default"]),
   ("PartialEq", ["cmp", "PartialEq"]), ("Eq", ["cmp", "Eq"]), ("PartialOrd", ["cmp", "PartialOrd"]),
   ("Ord", ["cmp", "Ord"]), ("String", ["string", "String"]),
   ("Iterator", ["iter", "Iterator"]),
   ("DoubleEndedIterator", ["iter", "DoubleEndedIterator"]),
   ("size_of", ["mem", "size_of"]), ("align_of", ["mem", "align_of"]), ("size_of_val", ["mem", "size_of_val"]),
   ("align_of_val", ["mem", "align_of_val"])]

/-- A path that begins with the name of the standard library, without that name. -/
def below_std (tab : Symtab) (p : PathId) : Option (List String) :=
  match path_names tab p with
  | "" :: root :: rest | root :: rest => if std_roots.contains root then some rest else none
  | [] => none

/-- The path of the library as a path of the tables. -/
def std_path (ge : Genv) (names : List String) : Option PathId := ("" :: "std" :: names).mapM (symbol ge.symbols)

/-- Something in the module has the name. -/
def declares (ge : Genv) (m : PathId) (n : SymId) : Bool :=
  let p := m ++ [n]
  ge.module_paths.contains p || has_key ge.adt_table p || has_key ge.alias_table p || has_key ge.fn_table p ||
    has_key ge.const_table p || has_key ge.static_table p || has_key ge.trait_table p || has_key ge.ctor_table p

def container_names : ContainerKind → List String
  | .CBox => ["boxed", "Box"]
  | .CRc => ["rc", "Rc"]
  | .CPhantom => ["marker", "PhantomData"]

def library_types : List LibTy :=
  [.Cell, .UnsafeCell, .RefCell, .Ref, .RefMut, .MaybeUninit, .ManuallyDrop, .NonNull, .Weak, .Vec, .Layout]

/-- The path is one of the library, or begins one. -/
def std_known (ge : Genv) (names : List String) : Bool :=
  names == ["sync"] || names == ["sync", "Arc"] || names == ["sync", "Weak"] ||
  library_types.any (fun k => (library_type_path k).drop 1 == names) ||
  [ContainerKind.CBox, .CRc, .CPhantom].any (container_names · == names) ||
  Library.functions.any (fun f => names.isPrefixOf f.path) || (std_path ge names).any fun p =>
    has_key ge.adt_table p || has_key ge.ctor_table p || has_key ge.fn_table p || has_key ge.trait_table p ||
      ge.module_paths.contains p

/-! ## The names around a block

Lean only. A block with items is a module of its own (`Elab/Blocks.lean`). A name that it
does not have is looked up in the block or the module around it. -/

/-- The module that the first name of `p` is looked up in: the innermost one that has the
name by `known`, or the module of the source. -/
def home_by (known : PathId → SymId → Bool) (tab : Symtab) (m p : PathId) : PathId :=
  if !m.getLast?.any (names_block tab) then m
  else
    let block := match p with
      | [] => none
      | n :: _ => if qualified_start tab n then none else (modules_around tab m).dropLast.find? (known · n)
    block.getD (source_module tab m)

/-- The name is declared in the module, or imported by name. -/
def has_name (ge : Genv) (m : PathId) (n : SymId) : Bool := declares ge m n || has_key ge.use_table (m ++ [n])

/-- The name is imported by a glob; the fuel is for the globs in the modules of globs. -/
def has_by_glob (ge : Genv) : Nat → PathId → SymId → Bool
  | 0, _, _ => false
  | k + 1, m, n => (ge.glob_imports.filter (·.1 == m)).any fun (_, q) =>
    (qualified_candidate ge.symbols (home_by (has_name ge) ge.symbols m q) q).any
      (fun q => has_name ge q n || has_by_glob ge k q n) ||
    (below_std ge.symbols q).any fun q => std_known ge (q ++ [symbol_name ge.symbols n])

def home (ge : Genv) (m p : PathId) : PathId :=
  home_by (fun m n => has_name ge m n || has_by_glob ge 4 m n) ge.symbols m p

/-- `qualified_candidate` for a path that is written in module `m`, which may be a block. -/
def qualified_path (ge : Genv) (m p : PathId) : Option PathId := qualified_candidate ge.symbols (home ge m p) p

/-! ## Looking up a path -/

def hits_at {α} (table : PathTable α) (qs : List PathId) : List PathId :=
  (qs.filter (has_key table)).eraseDups

/-- The entries of `table` that the path may mean in module `m`: declared in
the module, imported by name, or else imported by a glob. -/
def lookup_path_hits {α} (ge : Genv) (table : PathTable α) (m : PathId) : PathId → List PathId
  | [] => []
  | n :: ns =>
    let p := n :: ns
    let m := home ge m p
    let key := m ++ [n]
    let rooted := qualified_path ge m
    if qualified_start ge.symbols n then hits_at table (rooted p).toList
    else
      let aliases := (ge.use_table.filter (·.1 == key)).map (·.2)
      let direct := hits_at table ((m ++ p) :: (aliases.filterMap rooted).map (· ++ ns))
      let local_prefix := !ns.isEmpty &&
        (ge.module_paths.contains key || has_key ge.adt_table key || has_key ge.alias_table key)
      if !direct.isEmpty || local_prefix then direct
      else hits_at table
        ((((ge.glob_imports.filter (·.1 == m)).map (·.2)).filterMap rooted).map (· ++ p))

def type_namespace (ge : Genv) : PathTable Unit :=
  (ge.adt_table.map (·.1) ++ ge.alias_table.map (·.1)).map (·, ())

def is_union (ge : Genv) (p : PathId) : Bool := (ge.adt_table.lookup p).any fun i => match i with
  | .IUnion _ _ _ _ _ _ => true
  | _ => false

/-- How the values of a type are laid out, as its attributes `#[repr(..)]` say. `packed`
is the greatest alignment of a field, `align` the least one of the type, `int` the type
of the discriminant of an enum. -/
structure ReprOpts where
  c : Bool := false
  transparent : Bool := false
  packed : Option Nat := none
  align : Option Nat := none
  int : Option IntTy := none
  deriving Repr, BEq, Inhabited

def repr_hints (ge : Genv) (p : PathId) : List ReprHint :=
  (((ge.adt_table.lookup p).map item_attrs).getD []).flatMap fun a => match a with
    | .Repr hints => hints
    | _ => []

/-- The `repr` of the struct, enum or union `p`. -/
def repr_of (ge : Genv) (p : PathId) : ReprOpts :=
  (repr_hints ge p).foldl (fun r h => match h with
    | .ReprRust => r
    | .ReprC => { r with c := true }
    | .ReprTransparent => { r with transparent := true }
    | .ReprPacked n => { r with packed := some (min n (r.packed.getD n)) }
    | .ReprAlign n => { r with align := some (max n (r.align.getD n)) }
    | .ReprInt i => { r with int := some i }) {}

/-- The struct or enum a path means, through aliases. -/
def adt_owner : Nat → Genv → PathId → PathId → Option PathId
  | 0, _, _, _ => none
  | k + 1, ge, m, p => match lookup_path_hits ge (type_namespace ge) m p with
    | [q] =>
      if has_key ge.adt_table q then some q
      else match ge.alias_table.lookup q with
        | some (.TyAdt r []) => adt_owner k ge q.dropLast r.written_path
        | _ => none
    | _ => none

def lookup_path {α} (ge : Genv) (table : PathTable α) (m p : PathId) : Option PathId :=
  match lookup_path_hits ge table m p with
  | [q] => some q
  | [] =>
    if p.length < 2 then none
    else do
      let owner ← adt_owner (ge.alias_table.length + 1) ge m p.dropLast
      let q := owner ++ [last_name p]
      if has_key table q then some q else none
  | _ => none

/-! ## The items of the standard library -/

def no_local_type_name (ge : Genv) (m : PathId) (n : SymId) : Bool :=
  let p := m ++ [n]
  !ge.module_paths.contains p && !has_key ge.adt_table p && !has_key ge.alias_table p

def has_glob (ge : Genv) (m : PathId) : Bool := ge.glob_imports.any (·.1 == m)

def external_crate_is_visible (ge : Genv) (m : PathId) (name : String) : Bool :=
  let m := home ge m ((symbol ge.symbols name).toList)
  !has_glob ge m && match symbol ge.symbols name with
    | none => true
    | some n => no_local_type_name ge m n && !has_key ge.use_table (m ++ [n])

/-- The path means the item `names` of the standard library. `prelude`: its
last name alone does, too. -/
def standard_path (ge : Genv) (m p : PathId) (names : List String) (prelude : Bool) : Bool :=
  let spell := path_names ge.symbols
  let m := home ge m p
  let standard := fun q =>
    spell q == "" :: names || (spell q == names && external_crate_is_visible ge m "std")
  standard p || match p with
    | [n] => spell p == [names.getLastD ""] && no_local_type_name ge m n && !has_glob ge m &&
        match ge.use_table.lookup (m ++ [n]) with
          | some q => standard q
          | none => prelude
    | _ => false

/-- `panic!` is the macro of the standard library. -/
def standard_panic_macro (ge : Genv) (m : PathId) : Bool :=
  let m := home ge m ((symbol ge.symbols "panic").toList)
  let imports : List PathId := match symbol ge.symbols "panic" with
    | none => []
    | some n => (ge.use_table.filter (·.1 == m ++ [n])).map (·.2)
  let standard := fun p =>
    let names := path_names ge.symbols p
    ["std", "core"].any fun root => names == ["", root, "panic"] ||
      (names == [root, "panic"] && external_crate_is_visible ge m root)
  -- The modules of the library have no macro of this name.
  let globs := ge.glob_imports.filter fun (m', q) => m' == m && (below_std ge.symbols q).isNone
  if imports.isEmpty then globs.isEmpty else imports.all standard

def standard_container (ge : Genv) (m p : PathId) : ContainerKind → Bool
  | .CBox => standard_path ge m p ["std", "boxed", "Box"] true
  | .CRc => standard_path ge m p ["std", "rc", "Rc"] false
  | .CPhantom => standard_path ge m p ["std", "marker", "PhantomData"] false

def standard_new (ge : Genv) (m : PathId) (p : Option PathId) (k : ContainerKind) : Bool :=
  match p with
  | none => true
  | some q => !q.isEmpty && symbol_name ge.symbols (last_name q) == "new" && standard_container ge m q.dropLast k

/-- The path in `std` that the path means in module `m`. -/
def std_names : Nat → Genv → PathId → PathId → Option (List String)
  | 0, _, _, _ | _, _, _, [] => none
  | k + 1, ge, m, n :: ns =>
    let m := home ge m (n :: ns)
    let rest := path_names ge.symbols ns
    let name := symbol_name ge.symbols n
    if name == "" then below_std ge.symbols (n :: ns)
    else match (ge.use_table.filter (·.1 == m ++ [n])).map (·.2) with
      | [q] => ((below_std ge.symbols q).orElse fun _ => do
          let q ← qualified_path ge m q
          if q == m ++ [n] || q.isEmpty then none else std_names k ge q.dropLast [last_name q]).map (· ++ rest)
      | _ :: _ => none
      | [] =>
        if declares ge m n then none
        else if std_roots.contains name then some rest
        else
          -- A module of the library sees what is declared in it.
          let own := (below_std ge.symbols m).toList.map (· ++ [name])
          let globs := own ++ (ge.glob_imports.filter (·.1 == m)).filterMap fun (_, q) =>
            (below_std ge.symbols q).map (· ++ [name])
          ((globs.find? (std_known ge)).orElse fun _ => std_prelude.lookup name).map (· ++ rest)

/-- With one thread an `Arc` is an `Rc`. -/
def without_threads : List String → List String
  | "sync" :: "Arc" :: rest => "rc" :: "Rc" :: rest
  | "sync" :: "Weak" :: rest => "rc" :: "Weak" :: rest
  | names => names

def std_item (ge : Genv) (m p : PathId) : Option (List String) := (std_names 4 ge m p).map without_threads

/-- An item that another module of the crate has by a `use`: `a::f` with `pub use
self::b::f` in `a`. -/
def lookup_exported {α} (ge : Genv) (table : PathTable α) : Nat → PathId → PathId → Option PathId
  | 0, _, _ => none
  | k + 1, m, p => (lookup_path ge table m p).orElse fun _ => do
    if p.length < 2 && k > 0 then
      let n ← p.head?
      let m := home ge m p
      let q ← ge.use_table.lookup (m ++ [n])
      if (qualified_path ge m q).isNone then none
      lookup_exported ge table (k - 1) m q
    else
      let q ← qualified_path ge m p.dropLast
      if ge.module_paths.contains q then lookup_exported ge table k q [last_name p] else none

/-- An item of the crate, or else of the library. -/
def lookup_item {α} (ge : Genv) (table : PathTable α) (m p : PathId) : Option PathId :=
  (lookup_exported ge table 6 m p).orElse fun _ => do
    if !(lookup_path_hits ge table m p).isEmpty then none
    let q ← std_path ge (← std_item ge m p)
    if has_key table q then some q else none

def is_container (ge : Genv) (m p : PathId) (k : ContainerKind) : Bool :=
  standard_container ge m p k || std_item ge m p == some (container_names k)

/-- A type of the library that is not an item of `Library/Prelude.lean`. -/
def library_type (names : List String) (ts : List Ty) : Option Ty :=
  let find := fun k => if (library_type_path k).drop 1 == names then some (Ty.TyLib k) else none
  match ts with
  | [] => if (library_type_path .Layout).drop 1 == names then some (.TyLib .Layout .TyUnit) else none
  | [t] =>
    if names == container_names .CBox then some (.TyBox t)
    else if names == container_names .CRc then some (.TyRc t)
    else if names == container_names .CPhantom then some (.TyPhantom t)
    else ((library_types.filter (· != .Layout)).findSome? find).map (· t)
  | _ => none

/-- The path in `std` under which the functions of a built-in type are found. -/
def owner_names : Ty → Option (List String)
  | .TyBox _ => some (container_names .CBox)
  | .TyRc _ => some (container_names .CRc)
  | .TyLib k _ => some ((library_type_path k).drop 1)
  | .TyPtr .Shared _ => some ["const_ptr"]
  | .TyPtr .Mut _ => some ["mut_ptr"]
  | .TyArray _ _ | .TyArrayOf _ _ | .TyArrayVar _ _ => some ["array"]
  | .TySlice _ => some ["slice"]
  | .TyStr => some ["str"]
  | .TyChar => some ["char"]
  | .TyInt i => (int_types.find? (·.2 == i)).map ([·.1])
  | _ => none

/-- The function `n` of a built-in type in `Library/Signatures.lean`. -/
def owner_function (t : Ty) (n : String) : Option LibFn :=
  match t with
  | .TyInt _ => library_function ["int", n]
  | _ => (owner_names t).bind fun q => library_function (q ++ [n])

/-- The path under which the functions of a type are found. -/
def type_owner (ge : Genv) : Ty → Option PathId
  | .TyAdt p _ => p.resolved_path
  | t => (owner_names t).bind (std_path ge)

/-! ## Building the tables -/

/-- `type_owner` for the written type of an implementation in module `m`. -/
def impl_owner (ge : Genv) (m : PathId) : Ty → Option PathId
  | .TyAdt p _ => (adt_owner (ge.alias_table.length + 1) ge m p.written_path).orElse fun _ =>
      (std_item ge m p.written_path).bind (std_path ge)
  | .TyContainer p k _ =>
    if is_container ge m p k then std_path ge (container_names k)
    else adt_owner (ge.alias_table.length + 1) ge m p
  | t => type_owner ge t

/-! ### Associated types

Lean only. `Self::n` in the signatures of an implementation is replaced by its type,
so that no other part of the elaboration has to know of it. -/

mutual

/-- The type with `f u` in place of every `u` in it that `f` is defined for. -/
def replace_types (f : Ty → Option Ty) (t : Ty) : Ty :=
  match f t with
  | some u => u
  | none => match t with
    | .TyRef l m t => .TyRef l m (replace_types f t)
    | .TyPtr m t => .TyPtr m (replace_types f t)
    | .TyBox t => .TyBox (replace_types f t)
    | .TyRc t => .TyRc (replace_types f t)
    | .TyPhantom t => .TyPhantom (replace_types f t)
    | .TyContainer p k t => .TyContainer p k (replace_types f t)
    | .TyLib k t => .TyLib k (replace_types f t)
    | .TySlice t => .TySlice (replace_types f t)
    | .TyArray t n => .TyArray (replace_types f t) n
    | .TyArrayOf t n => .TyArrayOf (replace_types f t) (replace_types f n)
    | .TyCalc g ts => .TyCalc g (replace_types_list f ts)
    | .TyArrayVar t v => .TyArrayVar (replace_types f t) v
    | .TyTuple ts => .TyTuple (replace_types_list f ts)
    | .TyAdt p ts => .TyAdt p (replace_types_list f ts)
    | .TyDynFn ts t => .TyDynFn (replace_types_list f ts) (replace_types f t)
    | .TyFn u ts t => .TyFn u (replace_types_list f ts) (replace_types f t)
    | .TyCode t => .TyCode (replace_types f t)
    | t => t
termination_by structural t

def replace_types_list (f : Ty → Option Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => replace_types f t :: replace_types_list f ts
termination_by structural ts => ts

end

/-- `Self::n` in the signature of the function, by the types of the names `n`. -/
def settle_signature (tab : Symtab) (types : List (SymId × Ty)) (f : FnDecl) : FnDecl :=
  let settle := replace_types fun t => match t with
    | .TyAdt ⟨[s, n], none⟩ [] => if symbol_name tab s == "Self" then types.lookup n else none
    | _ => none
  let bounds := List.map fun b => match b with
    | .BTrait p ts => Bound.BTrait p (ts.map settle)
    | b => b
  let sig := f.sig
  .mk f.attrs f.vis { sig with
    gparams := sig.gparams.map fun g => match g with
      | .GPType v bs => .GPType v (bounds bs)
      | g => g
    preds := sig.preds.map fun w => match w with
      | .WType t bs => .WType (settle t) (bounds bs)
      | w => w
    args := sig.args.map (fun (p, t) => (p, settle t)), ret := sig.ret.map settle } f.body

def implemented_trait (ge : Genv) (m : PathId) : Item → Option (List String)
  | .IImpl _ _ (some tr) _ _ _ => std_item ge m tr
  | _ => none

/-- The associated types of `impl tr for B<T>`, for the implementation of another trait
for `B<U>`: what it has for `T` is `U`. -/
def types_of_impl (ge : Genv) (items : List (PathId × Item)) (tr : List String) (m : PathId) (head : Ty) :
    List (SymId × Ty) :=
  (items.findSome? fun (m', i) => match i with
    | .IImpl _ _ _ t ws _ =>
      if implemented_trait ge m' i != some tr || impl_owner ge m' t != impl_owner ge m head then none
      else
        let theta := match t, head with
          | .TyAdt _ ts, .TyAdt _ us => ts.zip us
          | _, _ => []
        some ((split_assoc_types ws).1.map fun (n, u) => (n, replace_types (List.lookup · theta) u))
    | _ => none).getD []

/-- The functions of the trait `Iterator` of the library that `impl Iterator for t` gets,
if it has the functions `fs` itself: a function of the type hides one of them. The second
list are those for items that are references, which speak of `Self::Pointee`. -/
def provided_functions (ge : Genv) (items : List (PathId × Item)) (m : PathId) (t : Ty) (fs : List FnDecl) :
    List FnDecl × List FnDecl :=
  let names := (fs ++ items.flatMap fun (m', i) => match i with
    | .IImpl _ _ none u _ gs => if impl_owner ge m' u == impl_owner ge m t then gs else []
    | _ => []).map function_name
  match (std_path ge ["iter", "Iterator"]).bind (ge.trait_table.lookup ·) with
  | some (.ITrait _ _ _ _ _ _ _ ds) =>
    (ds.filter fun f => !names.contains (function_name f)).partition fun f => f.sig.preds.isEmpty
  | _ => ([], [])

/-- `impl<T> Iterator for S<T>` whose items are `T`, for a `T` that is a reference to a
`U`: the other generics, the type and the conditions. -/
def for_references (item pointee : Ty) (gs : List Gparam) (t : Ty) (ws : List Wpred) :
    Option (List Gparam × Ty × List Wpred) :=
  match item, pointee with
  | .TyAdt ⟨[v], none⟩ [], .TyAdt ⟨[u], none⟩ [] =>
    let replace := replace_types fun t => if t == item then some (.TyRef none .Shared pointee) else none
    let bounds := List.map fun b => match b with
      | .BTrait p ts => Bound.BTrait p (ts.map replace)
      | b => b
    if !gs.any (fun g => match g with
      | .GPType n _ => n == v
      | _ => false) then none
    else some (gs.map (fun g => match g with
        | .GPType n bs => if n == v then .GPType u [] else .GPType n (bounds bs)
        | g => g), replace t,
      gs.flatMap (fun g => match g with
        | .GPType n bs => if n == v && !bs.isEmpty then [.WType (replace item) (bounds bs)] else []
        | _ => []) ++ ws.map fun w => match w with
        | .WType t bs => .WType (replace t) (bounds bs)
        | w => w)
  | _, _ => none

/-- The implementation without its associated types; for an iterator with the functions
that it does not write. -/
def settle_impl (ge : Genv) (items : List (PathId × Item)) : PathId × Item → List (PathId × Item)
  | (m, .IImpl a gs tr t ws fs) =>
    let (own, ws) := split_assoc_types ws
    let of := implemented_trait ge m (.IImpl a gs tr t ws fs)
    let types := own ++
      if of == some ["ops", "DerefMut"] then types_of_impl ge items ["ops", "Deref"] m t
      else if of == some ["iter", "DoubleEndedIterator"] then types_of_impl ge items ["iter", "Iterator"] m t
      else []
    let settle := fun types (fs : List FnDecl) =>
      if types.isEmpty then fs else fs.map (settle_signature ge.symbols types)
    match of, symbol ge.symbols "Item", symbol ge.symbols "Pointee" with
    | some ["iter", "Iterator"], some item, some pointee =>
      let (more, for_refs) := provided_functions ge items m t fs
      let whole := fun (types : List (SymId × Ty)) fs => (m, Item.IImpl a gs tr t ws (settle types fs))
      match types.lookup item with
      | some (.TyRef _ .Shared u) => [whole ((pointee, u) :: types) (fs ++ more ++ for_refs)]
      | some u =>
        let parameter := Ty.TyAdt (source_path [pointee]) []
        whole types (fs ++ more) :: match for_references u parameter gs t ws with
          | some (gs, t, ws) => [(m, .IImpl a gs tr t ws (settle ((pointee, parameter) :: types) for_refs))]
          | none => []
      | none => [whole types fs]
    | _, _, _ => [(m, .IImpl a gs tr t ws (settle types fs))]
  | i => [i]

/-- A function of `impl<gs> S where ws` as a function on its own. -/
def lift_function (gs : List Gparam) (ws : List Wpred) (f : FnDecl) : FnDecl :=
  let sig := f.sig
  .mk f.attrs f.vis { sig with gparams := gs ++ sig.gparams, preds := ws ++ sig.preds } f.body

/-- The functions of an implementation of the type itself. -/
def register_methods (m : PathId) (gs : List Gparam) (t : Ty) (ws : List Wpred) (fs : List FnDecl) (ge : Genv) :
    Genv × List PathId :=
  match impl_owner ge m t with
  | none => (ge, [])
  | some owner =>
    let entries := fs.map fun f => (owner ++ [function_name f], lift_function gs ws f)
    ({ ge with
      fn_table := entries ++ ge.fn_table
      fn_modules := entries.map (fun (q, _) => (q, m)) ++ ge.fn_modules
      fn_impls := entries.map (fun (q, _) => (q, gs, t)) ++ ge.fn_impls }, entries.map (·.1))

/-- Lean only: `deref`, `deref_mut` and the functions of `impl Iterator` are functions of
the type itself. The traits `Deref` and `Iterator` are not known as bounds. -/
def register_impl : PathId × Item → Genv → Genv
  | (m, .IImpl _ gs none t ws fs), ge => (register_methods m gs t ws fs ge).1
  | (m, .IImpl a gs (some tr) t ws fs), ge =>
    if [some ["ops", "Deref"], some ["ops", "DerefMut"]].contains (std_item ge m tr) then
      let (ge, ps) := register_methods m gs t ws fs ge
      { ge with deref_impls := ps ++ ge.deref_impls }
    else if [some ["iter", "Iterator"], some ["iter", "DoubleEndedIterator"]].contains (std_item ge m tr) then
      let (ge, ps) := register_methods m gs t ws fs ge
      { ge with iterators := ps ++ ge.iterators }
    else { ge with impl_table := (m, .IImpl a gs (some tr) t ws fs) :: ge.impl_table }
  | _, ge => ge

def register_items (items : List (PathId × Item)) (ge : Genv) : Genv :=
  let ge := items.foldr register_item ge
  (items.flatMap (settle_impl ge items)).foldr register_impl ge

def fn_module (ge : Genv) (p : PathId) : PathId := (ge.fn_modules.lookup p).getD p.dropLast

/-! ## `impl` as the type of a parameter

Lean only. `fn f(x: impl B)` is `fn f<T: B>(x: T)` with a `T` that has no name in the source.
In the tables the name is one of `impl_names`, and the parameter stands after the others. -/

def impl_names : List String := (List.range 16).map fun i => s!"impl {i}"

/-- The type parameter stands for an `impl`. -/
def names_impl (tab : Symtab) (v : TyvarId) : Bool := impl_names.contains (symbol_name tab v)

mutual

/-- The type with a type parameter in place of every `impl`. The state is the names that
are left, and the parameters. -/
def name_impls (word : SymId) : Ty → StateM (List SymId × List Gparam) Ty
  | .TyAdt p ts => do
    match p == ⟨[word], none⟩, ← get with
    | true, (v :: names, gs) => do
      set (names, gs ++ [.GPType v (impl_bounds ts)])
      return .TyAdt (source_path [v]) []
    | true, _ => return .TyAdt p ts
    | false, _ => return .TyAdt p (← name_impls_list word ts)
  | .TyRef l m t => return .TyRef l m (← name_impls word t)
  | .TyPtr m t => return .TyPtr m (← name_impls word t)
  | .TyContainer p k t => return .TyContainer p k (← name_impls word t)
  | .TySlice t => return .TySlice (← name_impls word t)
  | .TyArray t n => return .TyArray (← name_impls word t) n
  | .TyArrayOf t n => return .TyArrayOf (← name_impls word t) n
  | .TyTuple ts => return .TyTuple (← name_impls_list word ts)
  | t => return t

def name_impls_list (word : SymId) : List Ty → StateM (List SymId × List Gparam) (List Ty)
  | [] => return []
  | t :: ts => return (← name_impls word t) :: (← name_impls_list word ts)

end

mutual

/-- The type with `'static` for the lifetimes of references that are left out, as in the
type of a constant. -/
def static_refs : Ty → Ty
  | .TyRef l m t => .TyRef (l.orElse fun _ => some .LtStatic) m (static_refs t)
  | .TyPtr m t => .TyPtr m (static_refs t)
  | .TyBox t => .TyBox (static_refs t)
  | .TyRc t => .TyRc (static_refs t)
  | .TyLib k t => .TyLib k (static_refs t)
  | .TyContainer p k t => .TyContainer p k (static_refs t)
  | .TySlice t => .TySlice (static_refs t)
  | .TyArray t n => .TyArray (static_refs t) n
  | .TyArrayOf t n => .TyArrayOf (static_refs t) n
  | .TyTuple ts => .TyTuple (static_refs_list ts)
  | .TyAdt p ts => .TyAdt p (static_refs_list ts)
  | t => t

def static_refs_list : List Ty → List Ty
  | [] => []
  | t :: ts => static_refs t :: static_refs_list ts

end

/-- The signature without `impl` as the type of a parameter. -/
def settle_impls (tab : Symtab) (sig : FnSig) : FnSig :=
  match symbol tab "impl" with
  | none => sig
  | some word =>
    let (ts, _, gs) := (name_impls_list word (sig.args.map (·.2))).run (impl_names.filterMap (symbol tab), [])
    { sig with args := (sig.args.map (·.1)).zip ts, gparams := sig.gparams ++ gs }

def settle_impls_of (tab : Symtab) (f : FnDecl) : FnDecl := .mk f.attrs f.vis (settle_impls tab f.sig) f.body

mutual

/-- A lifetime is written in the type, or a reference stands without one. -/
def mentions_lifetime : Ty → Bool
  | .TyRef _ _ _ | .TyLifetime _ => true
  | .TyAdt _ ts | .TyTuple ts => mentions_lifetime_list ts
  | .TyBox t | .TyRc t | .TySlice t | .TyArray t _ | .TyArrayOf t _ | .TyLib _ t | .TyContainer _ _ t | .TyPtr _ t =>
    mentions_lifetime t
  | _ => false

def mentions_lifetime_list : List Ty → Bool
  | [] => false
  | t :: ts => mentions_lifetime t || mentions_lifetime_list ts

end

/-- A lifetime that is left out in the type of an associated constant is `'static`, but not if
the implementation has lifetimes. -/
def settle_constant (sig : FnSig) : FnSig :=
  if sig.is_value then { sig with ret := sig.ret.map static_refs } else sig

/-- The signatures of an item without what is left out in them. -/
def settle_item (tab : Symtab) : Item → Item
  | .IFn f => .IFn (settle_impls_of tab f)
  | .IImpl a gs tr t ws fs =>
    let bound := gs.any (· matches .GPLifetime _) || mentions_lifetime t
    let constant := fun (f : FnDecl) => if bound then f else .mk f.attrs f.vis (settle_constant f.sig) f.body
    .IImpl a gs tr t ws (fs.map (constant ∘ settle_impls_of tab))
  | .ITrait a v tr gs bs ws sigs ds =>
    .ITrait a v tr gs bs ws (sigs.map (settle_constant ∘ settle_impls tab))
      (ds.map fun f => .mk f.attrs f.vis (settle_constant (settle_impls tab f.sig)) f.body)
  | i => i

/-! ## Functions in blocks

They are visible in the whole block and see no variable around them. Such a
function has the path `[marker, depth, name]`, whose first name is outside the
table of symbols. -/

def block_marker (tab : Symtab) : SymId := tab.size

def local_fns (tab : Symtab) (ss : List Stmt) : List (SymId × FnDecl) :=
  ss.filterMap fun s => match s with
    | .SLocalFn f => some (function_name f, settle_impls_of tab f)
    | _ => none

/-- The names of the types, traits and modules declared in the module `m`. -/
def names_of_types (ge : Genv) (m : PathId) : List SymId :=
  (((type_namespace ge).map (·.1) ++ ge.trait_table.map (·.1) ++ ge.module_paths).filter (·.dropLast == m)).map last_name

/-- An item in a block of the function, not of a function in it, has one of the names. -/
def names_in_blocks (ge : Genv) (f : FnDecl) (names : List SymId) : Bool :=
  (all_stmts f.body).any fun s => match s with
    | .SLocalItem (.IMod _ n none) => ge.module_paths.any fun m => m.getLast? == some n && names.any (has_name ge m)
    | _ => false

/-- The environment and the module for what is in the block. -/
def enter_block (ge : Genv) (m : PathId) (b : Blk) : Genv × PathId :=
  match b.stmts with
  | .SLocalItem (.IMod _ n none) :: _ => (ge, m ++ [n])
  | ss =>
    let fs := local_fns ge.symbols ss
    (if fs.isEmpty then ge else { ge with block_functions := (m, fs) :: ge.block_functions }, m)

def local_fn_path (ge : Genv) (n : SymId) : Option PathId :=
  (ge.block_functions.findIdx? fun (_, fs) => (fs.lookup n).isSome).map fun i => [block_marker ge.symbols, i, n]

def is_block_path (ge : Genv) : PathId → Bool
  | [mark, _, _] => mark == block_marker ge.symbols
  | _ => false

/-- A function with the environment and the module its body is read in. -/
def function_context (ge : Genv) (p : PathId) : Option (Genv × PathId × FnDecl) :=
  if is_block_path ge p then match ge.block_functions.drop (p.getD 1 0) with
    | [] => none
    | (m, fs) :: rest => (fs.lookup (last_name p)).map fun f => ({ ge with block_functions := (m, fs) :: rest }, m, f)
  else (ge.fn_table.lookup p).map fun f =>
    ({ ge with block_functions := [], self_type := (ge.fn_impls.lookup p).map (·.2) }, fn_module ge p, f)

/-- The environment for the value of the static or constant `p`, and its module. -/
def item_context (ge : Genv) (p : PathId) : Genv × PathId :=
  ({ ge with block_functions := [], self_type := none }, p.dropLast)

/-! ## The crate -/

def build_genv (c : Crate) : Genv :=
  let (symbols, library) := prelude_items c.symtab
  let symbols := symbols ++ ((impl_names ++ derive_names).map source_bytes).toArray
  let root := ["", "std"].filterMap (symbol symbols)
  let (library, closures) := (number_items library).run 0
  let base := register_items (with_derived symbols (flatten_items library root)) { symbols }
  let modules := lift_items (symbols.size + 2) c.modules
  let modules := ((modules.mapM fun md => return { md with items := ← number_items md.items } :
    StateM Nat (List Module)).run closures).1
  let items := (modules.flatMap module_items).map fun (m, i) => (m, settle_item symbols i)
  let loaded := modules.flatMap fun md => md.path :: inline_modules_paths md.items md.path
  register_items (with_derived symbols items) { base with
    module_paths := modules.map (·.path) ++ base.module_paths, loaded_modules := loaded }

end RustLight
