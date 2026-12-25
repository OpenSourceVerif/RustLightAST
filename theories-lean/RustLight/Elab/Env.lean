import RustLight.Elab.Library
import RustLight.Elab.Prelude
import RustLight.Elab.Surface

/-!
# The tables of a crate and the lookup of paths

`theories/elab/RL_Env.thy`. A table is a list of entries, the first of which
counts.

Lean only: statics, the functions of generic implementations, statics and
constants in functions, and the names of the standard library.
-/

namespace RustLight

abbrev PathTable (α : Type) := List (PathId × α)

/-- The record `genv`. `ctor_table` gives for a constructor its type and its
fields; `block_functions` are the functions declared in the blocks around the
current place, innermost first; `late_types` says that types are left to the
instantiation of a function.

Lean only: `fn_impls` gives for a function of an `impl S` the parameters of the
`impl` and the type `S`; `self_type` is the type `Self` at the current place;
`local_items` are the statics and constants declared in functions, by the module
and the function, and `function_items` those of the current function; `assumed` are
the traits that the types have by the bounds of the current function; `deref_impls` are
the functions of `impl Deref` and `impl DerefMut`; `callables` gives for a type with a
bound like `Fn(A) -> B` the name of the trait, and the type `dyn Fn(A) -> B`. -/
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
  self_type : Option Ty := none
  local_items : List ((PathId × FnDecl) × List (SymId × PathId)) := []
  function_items : List (SymId × PathId) := []
  assumed : List (TraitId × Ty) := []
  deref_impls : List PathId := []
  callables : List (Ty × String × Ty) := []
  module_paths : List PathId := []
  loaded_modules : List PathId := []
  deriving Inhabited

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
  | (m, .IEnum a v n g w vs), ge =>
    let p := m ++ [n]
    { ge with
      adt_table := (p, .IEnum a v n g w vs) :: ge.adt_table
      ctor_table := vs.map (fun (k, fs) => (p ++ [k], p, fs)) ++ ge.ctor_table }
  | (m, .IUse _ u), ge =>
    let es := (import_entries u []).map fun (n, p) =>
      -- `use a::{self}` is `use a`
      if n.isSome && symbol_name ge.symbols (last_name p) == "self" then
        (if n == some (last_name p) then p.dropLast.getLast? else n, p.dropLast) else (n, p)
    { ge with
      use_table := es.filterMap (fun (n, p) => n.map fun n => (m ++ [n], p)) ++ ge.use_table
      glob_imports := (es.filter (·.1.isNone)).map (fun (_, p) => (m, p)) ++ ge.glob_imports }
  | (m, .IMod _ n _), ge => { ge with module_paths := (m ++ [n]) :: ge.module_paths }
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

/-- The path from the root that `p`, written in module `m`, begins with:
`crate`, `self` and `super` are followed; `::` leads out of the crate. -/
def qualified_candidate (tab : Symtab) (m : PathId) : PathId → Option PathId
  | [] => some m
  | n :: ns => match symbol_name tab n with
    | "crate" => some ns
    | "" => none
    | "self" => some (m ++ ns)
    | "super" => if m.isEmpty then none else qualified_candidate tab m.dropLast ns
    | _ => some (m ++ (n :: ns))

def qualified_start (tab : Symtab) (n : SymId) : Bool :=
  ["crate", "", "self", "super"].contains (symbol_name tab n)

def has_key {α} (table : PathTable α) (p : PathId) : Bool := (table.lookup p).isSome

def hits_at {α} (table : PathTable α) (qs : List PathId) : List PathId :=
  (qs.filter (has_key table)).eraseDups

/-- The entries of `table` that the path may mean in module `m`: declared in
the module, imported by name, or else imported by a glob. -/
def lookup_path_hits {α} (ge : Genv) (table : PathTable α) (m : PathId) : PathId → List PathId
  | [] => []
  | n :: ns =>
    let p := n :: ns
    let key := m ++ [n]
    let rooted := qualified_candidate ge.symbols m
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
  !has_glob ge m && match symbol ge.symbols name with
    | none => true
    | some n => no_local_type_name ge m n && !has_key ge.use_table (m ++ [n])

/-- The path means the item `names` of the standard library. `prelude`: its
last name alone does, too. -/
def standard_path (ge : Genv) (m p : PathId) (names : List String) (prelude : Bool) : Bool :=
  let spell := path_names ge.symbols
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
  let imports : List PathId := match symbol ge.symbols "panic" with
    | none => []
    | some n => (ge.use_table.filter (·.1 == m ++ [n])).map (·.2)
  let standard := fun p =>
    let names := path_names ge.symbols p
    ["std", "core"].any fun root => names == ["", root, "panic"] ||
      (names == [root, "panic"] && external_crate_is_visible ge m root)
  if imports.isEmpty then !has_glob ge m else imports.all standard

def standard_container (ge : Genv) (m p : PathId) : ContainerKind → Bool
  | .CBox => standard_path ge m p ["std", "boxed", "Box"] true
  | .CRc => standard_path ge m p ["std", "rc", "Rc"] false
  | .CPhantom => standard_path ge m p ["std", "marker", "PhantomData"] false

def standard_new (ge : Genv) (m : PathId) (p : Option PathId) (k : ContainerKind) : Bool :=
  match p with
  | none => true
  | some q => !q.isEmpty && symbol_name ge.symbols (last_name q) == "new" && standard_container ge m q.dropLast k

/-! ## The names of the standard library

Lean only: the types and functions of `Elab/Library.lean` and `Elab/Prelude.lean`.
A name means one of them if the crate has nothing of that name. -/

def std_roots : List String := ["std", "core", "alloc"]

/-- The names that every module sees, with their paths in `std`. -/
def std_prelude : List (String × List String) :=
  [("Option", ["option", "Option"]), ("Some", ["option", "Option", "Some"]), ("None", ["option", "Option", "None"]),
   ("Result", ["result", "Result"]), ("Ok", ["result", "Result", "Ok"]), ("Err", ["result", "Result", "Err"]),
   ("Box", ["boxed", "Box"]), ("Vec", ["vec", "Vec"]), ("drop", ["mem", "drop"]), ("Drop", ["ops", "Drop"]),
   ("Clone", ["clone", "Clone"]), ("Copy", ["marker", "Copy"]), ("Send", ["marker", "Send"]),
   ("Sync", ["marker", "Sync"]), ("Default", ["default", "Default"]), ("String", ["string", "String"])]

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
  library_types.any (fun k => (library_type_path k).drop 1 == names) ||
  [ContainerKind.CBox, .CRc, .CPhantom].any (container_names · == names) ||
  Library.functions.any (fun f => names.isPrefixOf f.path) || (std_path ge names).any fun p =>
    has_key ge.adt_table p || has_key ge.ctor_table p || has_key ge.fn_table p || has_key ge.trait_table p ||
      ge.module_paths.contains p

/-- The path in `std` that the path means in module `m`. -/
def std_names : Nat → Genv → PathId → PathId → Option (List String)
  | 0, _, _, _ | _, _, _, [] => none
  | k + 1, ge, m, n :: ns =>
    let rest := path_names ge.symbols ns
    let name := symbol_name ge.symbols n
    if name == "" then below_std ge.symbols (n :: ns)
    else match (ge.use_table.filter (·.1 == m ++ [n])).map (·.2) with
      | [q] => ((below_std ge.symbols q).orElse fun _ => do
          let q ← qualified_candidate ge.symbols m q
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

def std_item (ge : Genv) (m p : PathId) : Option (List String) := std_names 4 ge m p

/-- An item that another module of the crate has by a `use`: `a::f` with `pub use
self::b::f` in `a`. -/
def lookup_exported {α} (ge : Genv) (table : PathTable α) : Nat → PathId → PathId → Option PathId
  | 0, _, _ => none
  | k + 1, m, p => (lookup_path ge table m p).orElse fun _ => do
    if p.length < 2 && k > 0 then
      let n ← p.head?
      let q ← ge.use_table.lookup (m ++ [n])
      if (qualified_candidate ge.symbols m q).isNone then none
      lookup_exported ge table (k - 1) m q
    else
      let q ← qualified_candidate ge.symbols m p.dropLast
      if ge.module_paths.contains q then lookup_exported ge table k q [last_name p] else none

/-- An item of the crate, or else of the library. -/
def lookup_item {α} (ge : Genv) (table : PathTable α) (m p : PathId) : Option PathId :=
  (lookup_exported ge table 6 m p).orElse fun _ => do
    if !(lookup_path_hits ge table m p).isEmpty then none
    let q ← std_path ge (← std_item ge m p)
    if has_key table q then some q else none

def is_container (ge : Genv) (m p : PathId) (k : ContainerKind) : Bool :=
  standard_container ge m p k || std_item ge m p == some (container_names k)

/-- A type of the library that is not an item of `Elab/Prelude.lean`. -/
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
  | .TySlice _ => some ["slice"]
  | .TyStr => some ["str"]
  | _ => none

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
    | .TyArrayOf t n => .TyArrayOf (replace_types f t) n
    | .TyTuple ts => .TyTuple (replace_types_list f ts)
    | .TyAdt p ts => .TyAdt p (replace_types_list f ts)
    | .TyDynFn ts t => .TyDynFn (replace_types_list f ts) (replace_types f t)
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
  let sig := f.sig
  .mk f.attrs f.vis { sig with args := sig.args.map (fun (p, t) => (p, settle t)), ret := sig.ret.map settle } f.body

def implemented_trait (ge : Genv) (m : PathId) : Item → Option (List String)
  | .IImpl _ _ (some tr) _ _ _ => std_item ge m tr
  | _ => none

/-- The associated types of `impl Deref for B<T>`, for `impl DerefMut for B<U>`: what it
has for `T` is `U`. -/
def deref_types (ge : Genv) (items : List (PathId × Item)) (m : PathId) (head : Ty) : List (SymId × Ty) :=
  (items.findSome? fun (m', i) => match i with
    | .IImpl _ _ _ t ws _ =>
      if implemented_trait ge m' i != some ["ops", "Deref"] || impl_owner ge m' t != impl_owner ge m head then none
      else
        let theta := match t, head with
          | .TyAdt _ ts, .TyAdt _ us => ts.zip us
          | _, _ => []
        some ((split_assoc_types ws).1.map fun (n, u) => (n, replace_types (List.lookup · theta) u))
    | _ => none).getD []

/-- The implementation without its associated types. -/
def settle_impl (ge : Genv) (items : List (PathId × Item)) : PathId × Item → PathId × Item
  | (m, .IImpl a gs tr t ws fs) =>
    let (own, ws) := split_assoc_types ws
    let types := if implemented_trait ge m (.IImpl a gs tr t ws fs) == some ["ops", "DerefMut"] then
        own ++ deref_types ge items m t else own
    (m, .IImpl a gs tr t ws (if types.isEmpty then fs else fs.map (settle_signature ge.symbols types)))
  | i => i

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

/-- Lean only: `deref` and `deref_mut` are functions of the type itself. The trait
`Deref` is not known as a bound. -/
def register_impl : PathId × Item → Genv → Genv
  | (m, .IImpl _ gs none t ws fs), ge => (register_methods m gs t ws fs ge).1
  | (m, .ITrait a v tr gs bs ws fs ds), ge =>
    { ge with trait_table := (m ++ tr, .ITrait a v tr gs bs ws fs ds) :: ge.trait_table }
  | (m, .IImpl a gs (some tr) t ws fs), ge =>
    if [some ["ops", "Deref"], some ["ops", "DerefMut"]].contains (std_item ge m tr) then
      let (ge, ps) := register_methods m gs t ws fs ge
      { ge with deref_impls := ps ++ ge.deref_impls }
    else { ge with impl_table := (m, .IImpl a gs (some tr) t ws fs) :: ge.impl_table }
  | _, ge => ge

def register_items (items : List (PathId × Item)) (ge : Genv) : Genv :=
  let ge := items.foldr register_item ge
  (items.map (settle_impl ge items)).foldr register_impl ge

def fn_module (ge : Genv) (p : PathId) : PathId := (ge.fn_modules.lookup p).getD p.dropLast

/-! ## Functions in blocks

They are visible in the whole block and see no variable around them. Such a
function has the path `[marker, depth, name]`, whose first name is outside the
table of symbols. -/

def block_marker (tab : Symtab) : SymId := tab.size

def local_fns (ss : List Stmt) : List (SymId × FnDecl) :=
  ss.filterMap fun s => match s with
    | .SLocalFn f => some (function_name f, f)
    | _ => none

def enter_block (ge : Genv) (m : PathId) (b : Blk) : Genv :=
  let fs := local_fns b.stmts
  if fs.isEmpty then ge else { ge with block_functions := (m, fs) :: ge.block_functions }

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

/-! ## Statics and constants in functions

Lean only. They are in the tables of the crate, under the path
`[marker, i, j, k, name]`: the `k`-th in the `j`-th function of the `i`-th item
that has some. They are visible in the whole function; two of one name in the same
function cannot be told apart, and are not found. -/

/-- The blocks that are parts of the expression itself. -/
def own_blocks (e : Expr) : List Blk :=
  match e.kind with
  | .EBlock b | .ELoop b | .EWhile _ b | .EUnsafe b | .EFor _ _ b | .EIf _ b _ | .EIfLet _ _ b _
  | .EIfLetChain _ b _ => [b]
  | _ => []

def with_own_blocks (g : Blk → Blk) : EKind → EKind
  | .EBlock b => .EBlock (g b)
  | .ELoop b => .ELoop (g b)
  | .EWhile c b => .EWhile c (g b)
  | .EUnsafe b => .EUnsafe (g b)
  | .EFor p e b => .EFor p e (g b)
  | .EIf c b alt => .EIf c (g b) alt
  | .EIfLet p e b alt => .EIfLet p e (g b) alt
  | .EIfLetChain cs b alt => .EIfLetChain cs (g b) alt
  | k => k

/-- The block without the statements that fail the test, also in the blocks in it. -/
def filter_stmts (keep : Stmt → Bool) (b : Blk) : Blk :=
  let here := fun (b : Blk) => Blk.mk (b.stmts.filter keep) b.tail
  here (map_blk (fun e => .mk (with_own_blocks here e.kind) (typeof_expr e)) b)

/-- The statements of a block and of the blocks in it. -/
def all_stmts (b : Blk) : List Stmt :=
  let here := fun (b : Blk) => b.stmts ++ b.stmts.flatMap fun s => match s with
    | .SLetElse _ _ _ els => els.stmts
    | _ => []
  here b ++ (fold_blk (fun e inner => (own_blocks e).flatMap here ++ inner.flatten) b).flatten

def is_local_fn : Stmt → Bool
  | .SLocalFn _ => true
  | _ => false

def is_local_item : Stmt → Bool
  | .SLocalFn _ | .SLocalStatic _ _ _ _ | .SLocalConst _ _ _ => true
  | _ => false

/-- The statics and constants of a function, without those of functions in it. -/
def function_statics (f : FnDecl) : List Stmt :=
  (all_stmts (filter_stmts (!is_local_fn ·) f.body)).filter is_local_item

/-- The function, and those in its blocks. -/
def nested_functions : Nat → FnDecl → List FnDecl
  | 0, f => [f]
  | k + 1, f => f :: ((all_stmts f.body).flatMap fun s => match s with
    | .SLocalFn g => nested_functions k g
    | _ => [])

def register_local (m : PathId) (path : PathId) : Stmt → Genv → Genv
  | .SLocalStatic mode _ t e, ge =>
    { ge with static_table := (path, mode, t, e) :: ge.static_table, fn_modules := (path, m) :: ge.fn_modules }
  | .SLocalConst _ t e, ge =>
    { ge with const_table := (path, t, e) :: ge.const_table, fn_modules := (path, m) :: ge.fn_modules }
  | _, ge => ge

def register_function (i : Nat) (m : PathId) (f : FnDecl) (ge : Genv) : Genv :=
  let fs := ((nested_functions 8 f).filter fun g => !(function_statics g).isEmpty).eraseDups
  fs.zipIdx.foldl (fun ge (g, j) =>
    let items := (function_statics g).zipIdx.map fun (s, k) => (s, match s with
      | .SLocalStatic _ n _ _ | .SLocalConst n _ _ => (n, [block_marker ge.symbols, i, j, k, n])
      | _ => (0, []))
    let ge := items.foldl (fun ge (s, _, p) => register_local m p s ge) ge
    { ge with local_items := ((m, g), items.map (·.2)) :: ge.local_items }) ge

/-- The functions of the crate with their modules. -/
def all_functions (ge : Genv) : List (PathId × FnDecl) :=
  ge.fn_table.map (fun (p, f) => (fn_module ge p, f)) ++
  ge.impl_table.flatMap (fun (m, i) => match i with
    | .IImpl _ _ _ _ _ fs => fs.map (m, ·)
    | _ => []) ++
  ge.trait_table.flatMap fun (p, i) => match i with
    | .ITrait _ _ _ _ _ _ _ ds => ds.map (p.dropLast, ·)
    | _ => []

/-- The environment for the body of `f`. -/
def enter_function (ge : Genv) (m : PathId) (f : FnDecl) : Genv :=
  if (function_statics f).isEmpty then { ge with function_items := [] }
  else match ge.local_items.filter (·.1 == (m, f)) with
    | [(_, items)] => { ge with function_items := items }
    | _ => { ge with function_items := [] }

def function_item (ge : Genv) (n : SymId) : Option PathId :=
  match ge.function_items.filter (·.1 == n) with
  | [(_, p)] => some p
  | _ => none

/-- The environment for the value of the static or constant `p`, and its module. -/
def item_context (ge : Genv) (p : PathId) : Genv × PathId :=
  let items := (ge.local_items.find? fun (_, xs) => xs.any (·.2 == p)).map (·.2)
  ({ ge with block_functions := [], self_type := none, function_items := items.getD [] }, fn_module ge p)

/-! ## The length of an array -/

def const_nat : Nat → Genv → PathId → Expr → Option Nat
  | 0, _, _, _ => none
  | k + 1, ge, m, e =>
    let const := fun (p : PathId) => do
      let q ← match p with
        | [n] => (function_item ge n).orElse fun _ => lookup_item ge ge.const_table m p
        | _ => lookup_item ge ge.const_table m p
      let (_, e) ← ge.const_table.lookup q
      let (ge, m) := item_context ge q
      const_nat k ge m e
    match e.kind with
    | .ELit (.LInt n _) => if n < 0 then none else some n.toNat
    | .EVar (.Raw n) | .EVar (.Global n _) => const [n]
    | .EPath p [] => const p.written_path
    | .EBinOp op a b => do
      let x ← const_nat k ge m a
      let y ← const_nat k ge m b
      match op with
      | .OpAdd => some (x + y)
      | .OpMul => some (x * y)
      | .OpSub => if y ≤ x then some (x - y) else none
      | .OpDiv => if y == 0 then none else some (x / y)
      | _ => none
    | _ => none

/-- The value of the constant `p`, where it can be told without running anything. -/
def const_length (ge : Genv) (m : PathId) (p : PathId) : Option Nat :=
  const_nat (ge.const_table.length + 8) ge m (.mk (.EPath (source_path p) []) none)

/-! ## The crate -/

def build_genv (c : Crate) : Genv :=
  let (symbols, library) := prelude_items c.symtab
  let root := ["", "std"].filterMap (symbol symbols)
  let base := register_items (flatten_items library root) { symbols }
  let items := c.modules.flatMap module_items
  let loaded := c.modules.flatMap fun md => md.path :: inline_modules_paths md.items md.path
  let ge := register_items items { base with
    module_paths := c.modules.map (·.path) ++ base.module_paths, loaded_modules := loaded }
  (all_functions ge).zipIdx.foldl (fun ge ((m, f), i) => register_function i m f ge) ge

end RustLight
