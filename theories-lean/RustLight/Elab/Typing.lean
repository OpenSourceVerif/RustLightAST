import RustLight.Elab.Resolve

/-!
# Type inference and type checking

`theories/elab/RL_Typing.thy`. Inference gives every expression a type, with
type variables, unification, and obligations for what cannot be decided at
once. The checker reads the types back and accepts or rejects the tree.

The checker covers types and whether a place may be written. It does not check
borrows, moves, lifetimes or initialisation: programs are assumed to be
accepted by rustc.

Lean only: raw pointers, the types of the standard library, slice patterns, and
for a function that is elaborated for its type arguments (`Genv.late_types`) more
exact rules on what may be written, with the error codes of rustc.
-/

namespace RustLight

/-! ## Local variables -/

/-- Whether a variable may be written: no, once, or yes. -/
inductive BindingAccess
  | AccessShared
  | AccessUninit
  | AccessMut
  deriving Repr, BEq, DecidableEq

abbrev LocalTypes := List (Name × BindingAccess × Ty)

def binding_access_of : Mut → BindingAccess
  | .Shared => .AccessShared
  | .Mut => .AccessMut

def uninitialized_bindings (init : Option Expr) (bs : LocalTypes) : LocalTypes :=
  match init with
  | none => bs.map fun (x, access, t) => (x, if access == .AccessShared then .AccessUninit else access, t)
  | some _ => bs

/-- After the assignment that initialises it, a `let x;` cannot be written. -/
def after_assignment : Expr → LocalTypes → LocalTypes
  | .mk (.EAssign (.mk (.EVar x) _) _) _, env => env.map fun (y, access, t) =>
      (y, if x == y && access == .AccessUninit then .AccessShared else access, t)
  | _, env => env

/-! ## Written types

A name such as `u8` may also be the name of a declaration. -/

def written_primitive_name : Ty → Option String
  | .TyBool => some "bool"
  | .TyChar => some "char"
  | .TyInt i => (int_types.find? (·.2 == i)).map (·.1)
  | _ => none

def primitive_fallback_known (ge : Genv) (m : PathId) (ids : List SymId) : Bool :=
  let qualified := qualified_path ge
  let non_type := fun p => ge.module_paths.contains p || has_key ge.fn_table p || has_key ge.const_table p
  let explicit := fun scope => ge.use_table.all fun (key, target) =>
    !(ids.map fun n => scope ++ [n]).contains key || match qualified scope target with
      | none => false
      | some p => non_type p
  -- Lean only: globs of enums and of the modules of the library, and the modules around a block.
  let glob := fun scope target => (below_std ge.symbols target).any (!·.isEmpty) || match qualified scope target with
    | none => false
    | some p => has_key ge.adt_table p && !ids.any (fun n => has_key ge.ctor_table (p ++ [n])) ||
        ge.loaded_modules.contains p && explicit p && !has_glob ge p
  (modules_around ge.symbols m).all fun m =>
    explicit m && ge.glob_imports.all fun (scope, target) => scope != m || glob scope target

def resolve_written_primitive (ge : Genv) (m : PathId) (t : Ty) : Option Ty :=
  match written_primitive_name t with
  | none => some t
  | some name =>
    let ids := [name, "r#" ++ name].filterMap (symbol ge.symbols)
    match (ids.flatMap fun n => lookup_path_hits ge (type_namespace ge) m [n]).eraseDups with
    | [path] => some (.TyAdt ⟨path, some path⟩ [])
    | [] => if primitive_fallback_known ge m ids then some t else none
    | _ => none

/-! ## Type arguments -/

def formal_ids (gs : List Gparam) : List TyvarId :=
  gs.filterMap fun g => match g with
    | .GPType n _ | .GPConst n => some n
    | .GPLifetime _ => none

def adt_formals : Item → List Gparam
  | .IEnum _ _ _ gs _ _ | .IStruct _ _ _ gs _ _ | .IUnion _ _ _ gs _ _ => gs
  | _ => []

/-- A number is the argument for a parameter `const N: usize`, and a type for the others. -/
def arguments_fit : List Gparam → List Ty → Bool
  | .GPLifetime _ :: gs, ts => arguments_fit gs ts
  | .GPConst _ :: gs, t :: ts => (t matches .TyConst _ | .TyVar _) && arguments_fit gs ts
  | .GPType _ _ :: gs, t :: ts => !(t matches .TyConst _) && arguments_fit gs ts
  | _, _ => true

def type_args (gs : List Gparam) (ts : List Ty) : Option TyContext :=
  let ns := formal_ids gs
  if distinct ns && ns.length == ts.length && arguments_fit gs ts then some (ns.zip ts) else none

/-- A written type, with its names resolved, its aliases expanded and its type
parameters replaced. -/
def instantiated_type : Nat → Genv → PathId → TyContext → Option Ty → Ty → Option Ty
  | 0, _, _, _, _, _ => none
  | k + 1, ge, m, theta, self, written => do
    let t ← resolve_written_primitive ge m written
    let sub := instantiated_type k ge m theta self
    -- What is computed for a length may not use the parameters.
    let calculated := fun n =>
      let ge := { ge with
        const_params := if n matches .TyCalc _ _ then ge.const_params ++ theta.map fun (v, _) => (v, 0) else ge.const_params
        self_type := self.orElse fun _ => ge.self_type }
      (const_length ge m n).toOption
    match t with
    | .TySelf => match self with
      | some u => some u
      | none => do sub (← ge.self_type)
    | .TyVar i => theta.lookup i
    | .TyAdt p ts =>
      let ts := ts.filter fun t => match t with
        | .TyLifetime _ => false
        | _ => true
      let local_arg := match p.written_path, ts, p.resolved_path with
        | [n], [], none => theta.lookup n
        | _, _, _ => none
      match local_arg with
      | some u => some u
      | none => do
        let us ← ts.mapM sub
        let found := p.resolved_path.orElse fun _ => lookup_path ge (type_namespace ge) m p.written_path
        let names := if found.isSome then none else std_item ge m p.written_path
        match names.bind (library_type · us) with
        | some u => some u
        | none => do
        -- A constant as the argument for a parameter `const N: usize`
        let some q := found.orElse fun _ => names.bind (std_path ge) | (const_length ge m (.TyAdt p [])).toOption.map .TyConst
        match ge.alias_table.lookup q with
        | some u => do
          let gs ← ge.alias_params.lookup q
          let env ← type_args gs us
          instantiated_type k ge q.dropLast env none u
        | none => do
          let i ← ge.adt_table.lookup q
          let _ ← type_args (adt_formals i) us
          some (.TyAdt ⟨q, some q⟩ us)
    | .TyTuple ts => return .TyTuple (← ts.mapM sub)
    | .TyDynFn ts u => do
      let vs ← (callable_args ts).mapM sub
      match callable_code ts with
      | some code => return callable_type code vs (← sub u)
      | none => return dyn_callable (callable_mode ts) vs (← sub u)
    | .TyFn unsf ts u => return .TyFn unsf (← ts.mapM sub) (← sub u)
    | .TyRef _ mode u => return .TyRef none mode (← sub u)
    | .TyBox u => return .TyBox (← sub u)
    | .TyRc u => return .TyRc (← sub u)
    | .TyContainer p kind u =>
      if is_container ge m p kind then return container_type kind (← sub u) else sub (.TyAdt (source_path p) [u])
    | .TyPtr mode u => return .TyPtr mode (← sub u)
    | .TyLib kind u => return .TyLib kind (← sub u)
    | .TyArrayOf u n => do
      let parameter := match n with
        | .TyAdt ⟨[v], _⟩ [] => theta.lookup v
        | _ => none
      match parameter with
      | some (.TyConst k) => return .TyArray (← sub u) k
      | some (.TyVar v) => return .TyArrayVar (← sub u) v
      | _ => return .TyArray (← sub u) (← calculated n)
    | .TyCalc _ _ => return .TyConst (← calculated t)
    | .TyPhantom u => return .TyPhantom (← sub u)
    | .TyArray u n => return .TyArray (← sub u) n
    | .TySlice u => return .TySlice (← sub u)
    | .TyInfer | .TyBigInt => none
    | _ => some t

def alias_sizes (ge : Genv) : Nat :=
  (ge.alias_table.map fun (_, u) => ty_size u + 1).sum + (ge.self_type.map ty_size).getD 0

def type_at (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (t : Ty) : Option Ty :=
  instantiated_type (2 * ty_size t + alias_sizes ge + 1) ge m theta self t

mutual

/-- The type has no variable left. -/
def ground_type : Ty → Bool
  | .TyVar _ | .TyInfer | .TySelf | .TyBigInt | .TyContainer _ _ _ | .TyLifetime _ | .TyArrayOf _ _
  | .TyArrayVar _ _ => false
  | .TyAdt p ts => p.resolved_path.isSome && ground_types ts
  | .TyTuple ts => ground_types ts
  | .TyDynFn ts t | .TyFn _ ts t => ground_types ts && ground_type t
  | .TyRef _ _ t | .TyBox t | .TyRc t | .TyArray t _ | .TySlice t | .TyPhantom t | .TyPtr _ t | .TyLib _ t
  | .TyCode t => ground_type t
  | _ => true

def ground_types : List Ty → Bool
  | [] => true
  | t :: ts => ground_type t && ground_types ts

end

/-- A written type of the monomorphic fragment. -/
def semantic_ty : Nat → Genv → PathId → Ty → Option Ty
  | 0, _, _, _ => none
  | k + 1, ge, m, written => do
    let t ← resolve_written_primitive ge m written
    let sub := semantic_ty k ge m
    match t with
    | .TyAdt p [] => do
      let q ← match p.resolved_path with
        | some q => some q
        | none => lookup_path ge (type_namespace ge) m p.written_path
      match ge.alias_table.lookup q with
      | some u => semantic_ty k ge q.dropLast u
      | none => if has_key ge.adt_table q then some (.TyAdt ⟨q, some q⟩ []) else none
    | .TyTuple ts => return .TyTuple (← ts.mapM sub)
    | .TyBox u => return .TyBox (← sub u)
    | .TyRc u => return .TyRc (← sub u)
    | .TyContainer p kind u =>
      if kind == .CPhantom || !standard_container ge m p kind then none else return container_type kind (← sub u)
    | .TyRef _ mode u => return .TyRef none mode (← sub u)
    | _ => if wf_mono_ty t then some t else none

def decl_type (ge : Genv) (m : PathId) (t : Ty) : Option Ty :=
  semantic_ty (ty_size t + alias_sizes ge + 1) ge m t

/-! ## Signatures of functions and constructors -/

def field_types : Fields → List Ty
  | .FUnit => []
  | .FTuple fs => fs.map (·.2)
  | .FNamed fs => fs.map (·.2.2)

def signature_type (ge : Genv) (m : PathId) (f : FnDecl) : Option Ty := do
  let sig := f.sig
  if !sig.gparams.isEmpty || !sig.preds.isEmpty then none
  let ts ← sig.args.mapM fun (_, t) => decl_type ge m t
  let t ← decl_type ge m (sig.ret.getD .TyUnit)
  some (.TyDynFn ts t)

/-- The fields of a constructor, their types and the type it makes. -/
abbrev CtorSig := Fields × List Ty × Ty

def ctor_sig (ge : Genv) (p : PathId) : Option CtorSig := do
  let (adt, fs) ← ge.ctor_table.lookup p
  let ts ← (field_types fs).mapM fun raw =>
    (decl_type ge adt.dropLast raw).orElse fun _ => type_at ge adt.dropLast [] none raw
  some (fs, ts, .TyAdt ⟨adt, some adt⟩ [])

def applied_ctor (ge : Genv) (p : PathId) (us : List Ty) : Option CtorSig := do
  let (adt, fs) ← ge.ctor_table.lookup p
  let i ← ge.adt_table.lookup adt
  let theta ← type_args (adt_formals i) us
  let ts ← (field_types fs).mapM (type_at ge adt.dropLast theta none)
  some (fs, ts, .TyAdt ⟨adt, some adt⟩ us)

def ctor_for (ge : Genv) (p : PathId) : Ty → Option CtorSig
  | .TyAdt _ [] => ctor_sig ge p
  | .TyAdt _ us => applied_ctor ge p us
  | _ => none

def global_type (ge : Genv) (p : PathId) : Option Ty :=
  match function_context ge p with
  | some (defining_env, m, f) => signature_type defining_env m f
  | none => match ge.const_table.lookup p with
    | some (t, _) => decl_type ge p.dropLast t
    | none => do
      let (fs, ts, t) ← ctor_sig ge p
      match fs with
      | .FUnit => some t
      | .FTuple _ => some (.TyDynFn ts t)
      | _ => none

/-! ## Fields and patterns -/

def project_ty (ge : Genv) : Ty → Member → Option Ty
  | .TyTuple ts, .TupleIdx i => ts[i]?
  | .TyAdt p args, field => do
    let q ← p.resolved_path
    let (fs, ts, _) ← applied_ctor ge q args
    match fs, field with
    | .FTuple _, .TupleIdx i => ts[i]?
    | .FNamed gs, .NamedField n => ((gs.map (·.2.1)).zip ts).lookup n
    | _, _ => none
  | .TyRef _ _ t, field | .TyBox t, field | .TyRc t, field => project_ty ge t field
  | _, _ => none

def ctor_pattern_args : Fields → Option (List Pat) → Option (List Pat)
  | .FUnit, none => some []
  | .FTuple _, some ps => some ps
  | _, _ => none

/-- A pattern that looks through a reference by itself. A plain variable does
not. -/
def structural_pat : Pat → Bool
  | .PTuple _ | .PCtor _ _ | .PStruct _ _ _ | .PLit _ | .PRange _ _ _ | .PSlice _ _ _ => true
  | _ => false

def is_ref : Ty → Bool
  | .TyRef _ _ _ => true
  | _ => false

/-- The default binding mode below a reference; `none` is by value. -/
def adjust_binding : Option Mut → Mut → Option Mut
  | some .Shared, _ => some .Shared
  | _, m => some m

def binding_ty : Option Mut → Ty → Ty
  | none, t => t
  | some m, t => .TyRef none m t

/-- Lean only: the types of the elements and of the rest that a slice pattern with
`n` elements beside the rest is for. -/
def slice_pattern_types (t : Ty) (n : Nat) (rest : Bool) : Except String (Ty × Ty) :=
  match t with
  | .TyArray u k =>
    if !rest && n != k then .error s!"E0527: the pattern requires {n} elements but the array has {k}"
    else if n > k then .error s!"E0528: the pattern requires at least {n} elements but the array has {k}"
    else .ok (u, .TyArray u (k - n))
  | .TySlice u => .ok (u, .TySlice u)
  | _ => .error "E0529: expected an array or slice"

/-- The variables of a pattern for a value of type `t`, with their types. -/
def check_pat : Nat → Genv → Option Mut → Pat → Ty → Option LocalTypes
  | 0, _, _, _, _ => none
  | k + 1, ge, mode0, p, t =>
    let sub := check_pat k ge mode0
    let many := fun (ps : List Pat) (ts : List Ty) =>
      if ps.length == ts.length then ((ps.zip ts).mapM fun (q, u) => sub q u).map List.flatten else none
    if structural_pat p && is_ref t then match t with
      | .TyRef _ m u => check_pat k ge (adjust_binding mode0 m) p u
      | _ => none
    else match p with
    | .PWild => some []
    | .PVar mode (.Local s uid) => some [(.Local s uid, binding_access_of mode, binding_ty mode0 t)]
    | .PByRef mode (.Local s uid) =>
      if mode0.isNone then some [(.Local s uid, .AccessShared, .TyRef none mode t)] else none
    | .PAt mode (.Local s uid) q =>
      (sub q t).map ((.Local s uid, binding_access_of mode, binding_ty mode0 t) :: ·)
    | .PLit l => if lit_type (some t) l == some t then some [] else none
    | .PRef mode q => match t with
      | .TyRef _ m u => if mode == m then sub q u else none
      | _ => none
    | .PTuple ps => match t with
      | .TyTuple ts => many ps ts
      | _ => none
    | .PCtor path ps => do
      let q ← path.resolved_path
      let (fs, ts, out) ← ctor_for ge q t
      let args ← ctor_pattern_args fs ps
      if out == t then many args ts else none
    | .PStruct path ps rest => do
      let q ← path.resolved_path
      let (fs, ts, out) ← ctor_for ge q t
      match fs with
      | .FNamed gs =>
        if t == out && distinct (ps.map (·.1)) && (rest || gs.length == ps.length || is_union ge q) then
          (ps.mapM fun (n, pat) => do sub pat (← ((gs.map fun (g : Vis × SymId × Ty) => g.2.1).zip ts).lookup n)).map List.flatten
        else none
      | _ => none
    | .POr (q :: qs) => do
      let bs ← sub q t
      let bss ← qs.mapM (sub · t)
      if bss.all (same_set · bs) then some bs else none
    | .PRange lo _ hi =>
      if (match t with
          | .TyInt _ => true
          | _ => false) && (lo.toList ++ hi.toList).all (fun l => lit_type (some t) l == some t)
      then some [] else none
    | .PSlice before rest after => do
      let (u, v) ← (slice_pattern_types t (before.length + after.length) rest.isSome).toOption
      let bs ← (before ++ after).mapM (sub · u)
      match rest with
      | some (some (.Local s uid), mode) =>
        some ((.Local s uid, binding_access_of mode, binding_ty mode0 v) :: bs.flatten)
      | _ => some bs.flatten
    | _ => none

def pattern_types (ge : Genv) (p : Pat) (t : Ty) : Option LocalTypes :=
  check_pat (pat_size p + ty_size t + 1) ge none p t

/-! ## Operators -/

def comparison (op : Bop) : Bool := [.OpEq, .OpNe, .OpLt, .OpGt, .OpLe, .OpGe].contains op
def is_logic (op : Bop) : Bool := op == .OpAnd || op == .OpOr

def integer_ty : Ty → Bool
  | .TyInt _ => true
  | _ => false

def binary_type (op : Bop) (a b : Ty) : Option Ty :=
  if is_shift op then if integer_ty a && integer_ty b then some a else none
  else if a != b then none
  else if comparison op && (match a with
      | .TyPtr _ _ | .TyLib .NonNull _ => true
      | _ => false) then some .TyBool
  else if is_logic op then if a == .TyBool then some .TyBool else none
  else if comparison op then if a == .TyBool || a == .TyChar || integer_ty a then some .TyBool else none
  else if integer_ty a || (a == .TyBool && [Bop.OpBitAnd, .OpBitOr, .OpBitXor].contains op) then some a
  else none

def deref_type : Ty → Option Ty
  | .TyBox t | .TyRc t | .TyRef _ _ t | .TyPtr _ t | .TyLib .ManuallyDrop t | .TyLib .Ref t | .TyLib .RefMut t => some t
  | .TyLib .Vec t => some (.TySlice t)
  | _ => none

/-! ## `clone` and `Copy` -/

def derives (d : Derive) : Item → Bool
  | .IStruct attrs _ _ _ _ _ | .IEnum attrs _ _ _ _ _ | .IUnion attrs _ _ _ _ _ => attrs.any fun a => match a with
      | .Derive ds => ds.contains d
      | _ => false
  | _ => false

/-- Lean only: the crate has an `impl` of the trait `names` of the library for the
type at `q`. -/
def written_impl (ge : Genv) (names : List String) (q : PathId) : Bool :=
  ge.impl_table.any fun (m, i) => match i with
    | .IImpl _ _ (some tr) t _ _ => impl_owner ge m t == some q && std_item ge m tr == some names
    | _ => false

/-- A bound that says `Copy`, by itself or with a trait behind it. -/
def says_copy (ge : Genv) : Nat → PathId → Bound → Bool
  | 0, _, _ => true
  | k + 1, m, .BTrait p _ =>
    std_item ge m p == some ["marker", "Copy"] || match lookup_item ge ge.trait_table m p with
      | some tr => match ge.trait_table.lookup tr with
        | some (.ITrait _ _ _ _ supers _ _ _) => supers.any (says_copy ge k tr.dropLast)
        | _ => false
      | none => false
  | _, _, _ => false

def copy_bound (ge : Genv) (m : PathId) (bs : List Bound) : Bool := bs.any (says_copy ge (ge.trait_table.length + 1) m)

/-- The implementation of `Copy` for the type; whether it asks the same of the type
arguments. -/
def copy_impl (ge : Genv) (p : PathId) : Option Bool :=
  if ((ge.adt_table.lookup p).map (derives .DCopy)).getD false then some true
  else ge.impl_table.findSome? fun
    | (m, .IImpl _ gs (some tr) t ws _) =>
      if impl_owner ge m t == some p && std_item ge m tr == some ["marker", "Copy"] then
        some (gs.any (fun
          | .GPType _ bs => copy_bound ge m bs
          | _ => false) || ws.any fun
          | .WType _ bs => copy_bound ge m bs
          | _ => false)
      else none
    | _ => none

/-- Lean only: a type parameter while the body of its function is typed. Nothing is
known of it but the bounds in `Genv.assumed`, as in rustc. The type that the function is
elaborated for takes its place in the end. -/
def opaque_type (tab : Symtab) (v : TyvarId) : Ty := .TyAdt ⟨[v], some [tab.size + 1, v]⟩ []

/-- The type has the trait `names` of the library by a bound. -/
def assumes (ge : Genv) (names : List String) (t : Ty) : Bool :=
  (std_path ge names).any fun tr => ge.assumed.contains (tr, t)

mutual

/-- The type has a `clone`: that of the compiler or of the standard library, or
one that is written in the crate, which `clone_impl` finds. -/
def cloneable (ge : Genv) : Ty → Bool
  | .TyUnit | .TyBool | .TyChar | .TyInt _ | .TyRef _ .Shared _ | .TyRc _ | .TyPhantom _
  | .TyFn _ _ _ | .TyConst _ => true
  | .TyDynFn (.TyCode u :: _) _ => match ge.code_of u with
    | some (.Closure code) => code.clone
    | _ => !(u matches .TyRef _ .Mut _)
  | .TyDynFn _ _ => true
  | .TyBox t | .TyArray t _ => cloneable ge t
  | .TyTuple ts => cloneables ge ts
  | .TyAdt p args => match p.resolved_path.bind (List.lookup · ge.adt_table) with
    | none => assumes ge ["clone", "Clone"] (.TyAdt p []) || assumes ge ["marker", "Copy"] (.TyAdt p [])
    | some i => (derives .DClone i && cloneables ge args) || p.resolved_path.any (written_impl ge ["clone", "Clone"])
  | .TyPtr _ _ | .TyNever | .TyLib .NonNull _ | .TyLib .Weak _ | .TyLib .Layout _ => true
  | .TyLib .Vec t | .TyLib .ManuallyDrop t | .TyLib .RefCell t => cloneable ge t
  | .TyLib .MaybeUninit t | .TyLib .Cell t => copyable ge t
  | _ => false

def cloneables (ge : Genv) : List Ty → Bool
  | [] => true
  | t :: ts => cloneable ge t && cloneables ge ts

/-- `Copy` -/
def copyable (ge : Genv) : Ty → Bool
  | .TyUnit | .TyBool | .TyChar | .TyInt _ | .TyRef _ .Shared _ | .TyPhantom _ => true
  | .TyTuple ts => copyables ge ts
  | .TyArray t _ => copyable ge t
  | .TyAdt p ts => match p.resolved_path.bind (List.lookup · ge.adt_table) with
    | none => assumes ge ["marker", "Copy"] (.TyAdt p [])
    | some _ => (p.resolved_path.bind (copy_impl ge)).any fun asks => !asks || copyables ge ts
  | .TyPtr _ _ | .TyFn _ _ _ | .TyConst _ | .TyNever | .TyLib .NonNull _ | .TyLib .Layout _ => true
  | .TyLib .MaybeUninit t | .TyLib .ManuallyDrop t => copyable ge t
  | .TyDynFn (.TyCode u :: _) _ => match ge.code_of u with
    | some (.Closure code) => code.copy
    | _ => (u matches .TyAdt _ _ | .TyFn _ _ _ | .TyRef _ .Shared _)
  | _ => false

def copyables (ge : Genv) : List Ty → Bool
  | [] => true
  | t :: ts => copyable ge t && copyables ge ts

end

def builtin_copy (ge : Genv) (t : Ty) : Bool := copyable ge t

def has_inherent_clone (ge : Genv) : Ty → Bool
  | .TyRef _ _ t | .TyBox t | .TyRc t => has_inherent_clone ge t
  | .TyAdt p _ => (p.resolved_path.bind fun q => ge.fn_table.lookup (q ++ [SYM_CLONE])).isSome
  | _ => false

def builtin_clone_result (ge : Genv) : Ty → Option Ty
  | .TyRef l mode t =>
    if cloneable ge t then some t
    else if mode == .Shared then some (.TyRef l .Shared t)
    else builtin_clone_result ge t
  | t => if cloneable ge t then some t else none

def clone_result (ge : Genv) (t : Ty) : Option Ty :=
  if has_inherent_clone ge t then none else builtin_clone_result ge t

def var_type (ge : Genv) (env : LocalTypes) : Name → Option Ty
  | .Global _ q => global_type ge q
  | x => (env.lookup x).map fun (p : BindingAccess × Ty) => p.2

/-! ## What may be written

The first flag says that a `&mut` or an owner in the place may be used for
writing, the second that the place itself may be written. -/

def deref_write_access : Ty → Bool × Bool → Bool × Bool
  | .TyRef _ mode _, (accessible, _) =>
    let writable := accessible && mode == .Mut
    (writable, writable)
  | .TyBox _, access => access
  | _, _ => (false, false)

def field_write_access : Ty → Bool × Bool → Bool × Bool
  | .TyRef l mode t, access => field_write_access t (deref_write_access (.TyRef l mode t) access)
  | .TyBox t, access => field_write_access t access
  | .TyRc _, _ => (false, false)
  | _, access => access

def place_access (env : LocalTypes) : Expr → Bool × Bool
  | .mk (.EVar x) _ => match env.lookup x with
    | some (.AccessMut, _) => (true, true)
    | some (.AccessShared, _) => (true, false)
    | _ => (false, false)
  | .mk (.EIndex e _) _ | .mk (.EField e _) _ => match typeof_expr e with
    | some t => field_write_access t (place_access env e)
    | none => (false, false)
  | .mk (.EUnOp .OpDeref e) _ => match typeof_expr e with
    | some t => deref_write_access t (place_access env e)
    | none => (false, false)
  | .mk (.EBoxNew _ _) _ => (true, true)
  | _ => (true, false)

def compound_writable (env : LocalTypes) (e : Expr) : Bool := (place_access env e).2

def assign_writable (env : LocalTypes) (e : Expr) : Bool :=
  match e with
  | .mk (.EVar x) _ => match env.lookup x with
    | some (.AccessMut, _) | some (.AccessUninit, _) => true
    | _ => false
  | .mk (.EIndex _ _) _ | .mk (.EField _ _) _ | .mk (.EUnOp .OpDeref _) _ => compound_writable env e
  | _ => false

/-! ### In the elaboration of an instance

Lean only: what is wrong, with the error code of rustc. -/

/-- What is done to a place. -/
inductive WriteUse
  | Assign | Compound | Borrow
  deriving Repr, BEq, DecidableEq

/-- The marks in the types of the variables: the innermost loop, whose type is that
of its `break`, the border of a closure, and an `unsafe` block. A label is marked by
its name. -/
def LOOP_MARK : Name := .Gen 0
def CLOSURE_MARK : Name := .Gen 1
def UNSAFE_MARK : Name := .Gen 2

/-- Only a place can be assigned to. Whether it is mutable is a question for
`RustLight/Borrow/Moves.lean`, as in rustc. -/
def write_error (ge : Genv) (use : WriteUse) (e : Expr) : Option String :=
  if use == .Borrow || place_expr ge e then none
  else some (if use == .Assign then "E0070: invalid left-hand side of an assignment"
    else "E0067: invalid left-hand side of an assignment")

/-! ## The state of inference -/

/-- `IKInt`: the type of an integer literal without a suffix. -/
inductive IvarKind
  | IKGeneral
  | IKInt
  deriving Repr, BEq, DecidableEq

/-- What is still to be decided when more is known about the types. The last
type is that of the result. -/
inductive Obligation
  | ObField (t : Ty) (f : Member) (out : Ty)
  | ObDeref (t out : Ty)
  | ObClone (t out : Ty)
  | ObUnOp (op : Uop) (t : Ty)
  | ObBinOp (op : Bop) (a b out : Ty)
  | ObCast (a b : Ty)
  | ObCopy (t : Ty) (code : String)
  | ObLitRange (neg : Bool) (n : Int) (suffix : Option IntTy) (t : Ty)
  /-- `sum` or `product` of items of type `t` -/
  | ObSum (t out : Ty)
  /-- `collect` of items of type `t` -/
  | ObCollect (t out : Ty)
  deriving Repr, BEq

structure IState where
  next_ivar : Nat := 0
  ivar_kinds : List (Nat × IvarKind) := []
  ivar_subst : List (Nat × Ty) := []
  obligations : List Obligation := []
  write_checks : List (WriteUse × LocalTypes × Expr) := []
  /-- Lean only: the variables that stand for the type of an expression that does
  not return, and those of the loops that a `break` leaves. -/
  diverging : List Nat := []
  left_loops : List Nat := []
  /-- Lean only, to find a closure that changes what it captures and is called without
  `mut`: the closures, by the numbers in their marks, the last one first; the variables
  that hold one, and whether in an `Rc`; the calls of variables. -/
  closures : List Nat := []
  closure_vars : List (Name × Nat × Bool) := []
  closure_calls : List (LocalTypes × Name) := []
  /-- Lean only: the variables for type arguments with a bound like `Fn(A) -> B`. -/
  callable_vars : List Nat := []

abbrev Infer := StateT IState Elab

def lift_i {α} (x : Option α) (why : String) : Infer α := match x with
  | some v => pure v
  | none => throw why

def guard_i (ok : Bool) (why : String) : Infer Unit := if ok then pure () else throw why

def opt_i {α β} (f : α → Infer β) : Option α → Infer (Option β)
  | none => pure none
  | some x => some <$> f x

def fresh_ivar (kind : IvarKind) : Infer Ty := modifyGet fun s =>
  (.TyVar s.next_ivar, { s with next_ivar := s.next_ivar + 1, ivar_kinds := (s.next_ivar, kind) :: s.ivar_kinds })

def resolve_ty_fuel : Nat → List (Nat × Ty) → Ty → Ty
  | 0, _, t => t
  | k + 1, sub, t =>
    let visit := resolve_ty_fuel k sub
    match t with
    | .TyVar v => match sub.lookup v with
      | none => t
      | some u => visit u
    | .TyRef _ mode u => .TyRef none mode (visit u)
    | .TyBox u => .TyBox (visit u)
    | .TyRc u => .TyRc (visit u)
    | .TyTuple ts => .TyTuple (ts.map visit)
    | .TyArray u n => .TyArray (visit u) n
    | .TySlice u => .TySlice (visit u)
    | .TyPhantom u => .TyPhantom (visit u)
    | .TyAdt p ts => .TyAdt p (ts.map visit)
    | .TyDynFn ts u => .TyDynFn (ts.map visit) (visit u)
    | .TyFn unsf ts u => .TyFn unsf (ts.map visit) (visit u)
    | .TyArrayVar u v => match sub.lookup v with
      | some (.TyConst n) => .TyArray (visit u) n
      | some (.TyVar w) => visit (.TyArrayVar u w)
      | _ => .TyArrayVar (visit u) v
    | .TyPtr mode u => .TyPtr mode (visit u)
    | .TyLib kind u => .TyLib kind (visit u)
    | .TyCode u => .TyCode (visit u)
    | _ => t

def subst_size (s : IState) : Nat := (s.ivar_subst.map fun (_, t) => ty_size t + 1).sum

/-- The type with everything known about its variables. -/
def resolve_ivar (s : IState) (t : Ty) : Ty := resolve_ty_fuel (ty_size t + subst_size s + 1) s.ivar_subst t

mutual

def occurs_ivar (v : TyvarId) : Ty → Bool
  | .TyVar w => v == w
  | .TyRef _ _ t | .TyBox t | .TyRc t | .TyArray t _ | .TySlice t | .TyPhantom t | .TyPtr _ t | .TyLib _ t
  | .TyCode t => occurs_ivar v t
  | .TyTuple ts | .TyAdt _ ts => occurs_ivars v ts
  | .TyDynFn ts t | .TyFn _ ts t => occurs_ivars v ts || occurs_ivar v t
  | .TyArrayVar t w => v == w || occurs_ivar v t
  | _ => false

def occurs_ivars (v : TyvarId) : List Ty → Bool
  | [] => false
  | t :: ts => occurs_ivar v t || occurs_ivars v ts

end

def kind_of (s : IState) (v : TyvarId) : Option IvarKind := s.ivar_kinds.lookup v

def bind_ivar (v : TyvarId) (t : Ty) (s : IState) : Option IState := do
  if occurs_ivar v t then none
  let kind ← kind_of s v
  if kind == .IKGeneral || integer_ty t || (match t with
      | .TyVar w => kind_of s w == some .IKInt
      | _ => false)
  then some { s with ivar_subst := (v, t) :: s.ivar_subst } else none

def unify_ty_fuel : Nat → Ty → Ty → IState → Option IState
  | 0, _, _, _ => none
  | k + 1, a, b, s =>
    let x := resolve_ivar s a
    let y := resolve_ivar s b
    let sub := unify_ty_fuel k
    let many := fun (xs ys : List Ty) =>
      if xs.length == ys.length then (xs.zip ys).foldlM (fun state (u, v) => sub u v state) s else none
    if x == y then some s
    else match x, y with
    | .TyVar v, .TyVar w => if kind_of s v == some .IKInt then bind_ivar w x s else bind_ivar v y s
    | .TyVar v, _ => bind_ivar v y s
    | _, .TyVar w => bind_ivar w x s
    | .TyRef _ mode u, .TyRef _ mode' v => if mode == mode' then sub u v s else none
    | .TyBox u, .TyBox v | .TyRc u, .TyRc v | .TySlice u, .TySlice v | .TyPhantom u, .TyPhantom v => sub u v s
    | .TyArray u i, .TyArray v j => if i == j then sub u v s else none
    | .TyArrayVar u i, .TyArray v n | .TyArray u n, .TyArrayVar v i => (sub u v s).bind (sub (.TyVar i) (.TyConst n))
    | .TyArrayVar u i, .TyArrayVar v j => (sub u v s).bind (sub (.TyVar i) (.TyVar j))
    | .TyPtr mode u, .TyPtr mode' v => if mode == mode' then sub u v s else none
    | .TyLib kind u, .TyLib kind' v => if kind == kind' then sub u v s else none
    | .TyTuple us, .TyTuple vs => many us vs
    | .TyAdt p us, .TyAdt q vs =>
      if p.resolved_path.isSome && p.resolved_path == q.resolved_path then many us vs else none
    | .TyDynFn us u, .TyDynFn vs v =>
      if callable_mode us != callable_mode vs then none
      else ((many (callable_args us) (callable_args vs)).bind (sub u v)).bind fun s =>
        match callable_code us, callable_code vs with
        | some a, some b => sub a b s
        -- It is not known yet that this is no `dyn Fn`.
        | none, none | some (.TyVar _), none | none, some (.TyVar _) => some s
        | _, _ => none
    | .TyFn i us u, .TyFn j vs v => if i == j then (many us vs).bind (sub u v) else none
    | _, _ => none

mutual

/-- A type for a message. -/
def show_ty : Ty → String
  | .TyUnit => "()"
  | .TyBool => "bool"
  | .TyChar => "char"
  | .TyInt i => ((int_types.find? (·.2 == i)).map (·.1)).getD ""
  | .TyBigInt => "BigInt"
  | .TyStr => "str"
  | .TyNever => "!"
  | .TyTuple ts => "(" ++ show_tys ts ++ ")"
  | .TyRef _ m t => (if m == .Mut then "&mut " else "&") ++ show_ty t
  | .TyBox t => "Box<" ++ show_ty t ++ ">"
  | .TyRc t => "Rc<" ++ show_ty t ++ ">"
  | .TyDynFn (.TyCalls m :: ts) t => "dyn " ++ callable_trait m ++ "(" ++ show_tys ts ++ ") -> " ++ show_ty t
  | .TyDynFn (.TyCode _ :: ts) t | .TyDynFn ts t => "fn(" ++ show_tys ts ++ ") -> " ++ show_ty t
  | .TyCalls m => callable_trait m
  | .TyCode _ => ""
  | .TyFn k ts t => fn_words k ++ "(" ++ show_tys ts ++ ") -> " ++ show_ty t
  | .TyPhantom t => "PhantomData<" ++ show_ty t ++ ">"
  | .TyAdt p [] => s!"type#{p.written_path}"
  | .TyAdt p ts => s!"type#{p.written_path}" ++ "<" ++ show_tys ts ++ ">"
  | .TySlice t => "[" ++ show_ty t ++ "]"
  | .TyArray t n => "[" ++ show_ty t ++ s!"; {n}]"
  | .TyVar v => s!"?{v}"
  | .TySelf => "Self"
  | .TyInfer => "_"
  | .TyContainer p _ t => s!"container#{p}<" ++ show_ty t ++ ">"
  | .TyPtr m t => (if m == .Mut then "*mut " else "*const ") ++ show_ty t
  | .TyLib .Layout _ => "Layout"
  | .TyLib k t => (library_type_path k).getLastD "" ++ "<" ++ show_ty t ++ ">"
  | .TyLifetime _ => "'_"
  | .TyArrayOf t _ => "[" ++ show_ty t ++ "; ..]"
  | .TyCalc _ _ => ".."
  | .TyConst n => toString n
  | .TyArrayVar t _ => "[" ++ show_ty t ++ "; _]"

def show_tys : List Ty → String
  | [] => ""
  | [t] => show_ty t
  | t :: ts => show_ty t ++ ", " ++ show_tys ts

end

def unify_ty (a b : Ty) : Infer Unit := do
  let s ← get
  match unify_ty_fuel (ty_size a + ty_size b + subst_size s + 1) a b s with
  | some s' => set s'
  | none => throw s!"E0308: mismatched types: {show_ty (resolve_ivar s b)} expected, {show_ty (resolve_ivar s a)} found"

def current_ty (t : Ty) : Infer Ty := do return resolve_ivar (← get) t

/-- An expression of type `!` fits everywhere. -/
def coerce_ty (actual expected : Ty) : Infer Unit := do
  let a ← current_ty actual
  if a == .TyNever then return () else unify_ty a expected

def expect_ty (t : Ty) : Option Ty → Infer Unit
  | none => return ()
  | some u => coerce_ty t u

def annotate_i (want : Option Ty) (node : EKind) (t : Ty) : Infer Expr := do
  expect_ty t want
  return .mk node (some t)

/-! ## Obligations -/

inductive ObligationStatus
  | Pending
  | Invalid
  | Solved (action : Infer Unit)

def type_equation (t : Option Ty) (out : Ty) : ObligationStatus := match t with
  | none => .Invalid
  | some t => .Solved (unify_ty t out)

def projection_pending : Ty → Bool
  | .TyVar _ => true
  | .TyRef _ _ t | .TyBox t | .TyRc t => projection_pending t
  | _ => false

def pending_ty : Ty → Bool
  | .TyVar _ => true
  | _ => false

mutual

/-- The type with `i32` for the integer variables, to ask whether it can be
cloned without deciding the variables. -/
def clone_probe (s : IState) : Ty → Ty
  | .TyVar v => if kind_of s v == some .IKInt then .TyInt .I32 else .TyVar v
  | .TyRef l mode t => .TyRef l mode (clone_probe s t)
  | .TyBox t => .TyBox (clone_probe s t)
  | .TyArray t n => .TyArray (clone_probe s t) n
  | .TyLib k t => .TyLib k (clone_probe s t)
  | .TyTuple ts => .TyTuple (clone_probes s ts)
  | .TyAdt p ts => .TyAdt p (clone_probes s ts)
  | t => t

def clone_probes (s : IState) : List Ty → List Ty
  | [] => []
  | t :: ts => clone_probe s t :: clone_probes s ts

end

def clone_candidate (ge : Genv) (s : IState) : Ty → Option Ty
  | .TyRef l mode t =>
    if cloneable ge (clone_probe s t) then some t
    else if mode == .Shared then some (.TyRef l .Shared t)
    else clone_candidate ge s t
  | t => if cloneable ge (clone_probe s t) then some t else none

mutual

def clone_pending : Ty → Bool
  | .TyVar _ => true
  | .TyRef _ _ t | .TyBox t | .TyArray t _ | .TyLib _ t => clone_pending t
  | .TyTuple ts => clones_pending ts
  | _ => false

def clones_pending : List Ty → Bool
  | [] => false
  | t :: ts => clone_pending t || clones_pending ts

end

def fieldless_enum (ge : Genv) : Ty → Bool
  | .TyAdt p _ => (p.resolved_path.bind (List.lookup · ge.adt_table)).any fun i => match i with
    | .IEnum _ _ _ _ _ vs => vs.all (·.2 == .FUnit)
    | _ => false
  | _ => false

def unsized_type : Ty → Bool
  | .TyDynFn (.TyCode _ :: _) _ => false
  | .TyDynFn _ _ | .TySlice _ | .TyStr => true
  | .TyLib .Cell t | .TyLib .UnsafeCell t | .TyLib .RefCell t | .TyLib .ManuallyDrop t => unsized_type t
  | _ => false

/-- `e as t` for an `e` of type `a`. Raw pointers, and enums without fields, are only
found in the elaboration of an instance. -/
def cast_allowed (ge : Genv) (a t : Ty) : Bool :=
  match a, t with
  | .TyInt _, .TyInt _ | .TyBool, .TyInt _ | .TyChar, .TyInt _ => true
  | .TyInt .U32, .TyChar => ge.late_types
  | .TyPtr _ u, .TyInt _ => ge.late_types && !unsized_type u
  | .TyInt .Usize, .TyPtr _ u => ge.late_types && !unsized_type u
  | .TyPtr _ (.TyArray u _), .TyPtr _ (.TySlice v) => ge.late_types && u == v
  | .TyPtr _ u, .TyPtr _ v => ge.late_types && (!unsized_type v || unsized_type u)
  | .TyFn _ _ _, .TyInt _ => ge.late_types
  | .TyFn _ _ _, .TyPtr _ u => ge.late_types && !unsized_type u
  | a, .TyInt _ => ge.late_types && fieldless_enum ge a
  | _, _ => false

def obligation_step (ge : Genv) (s : IState) : Obligation → ObligationStatus
  | .ObField a f out =>
    let t := resolve_ivar s a
    if projection_pending t then .Pending else type_equation (project_ty ge t f) out
  | .ObDeref a out =>
    let t := resolve_ivar s a
    if pending_ty t then .Pending else type_equation (deref_type t) out
  | .ObClone a out =>
    let t := resolve_ivar s a
    if has_inherent_clone ge t then .Invalid
    else if clone_pending (clone_probe s t) then .Pending
    else type_equation (clone_candidate ge s t) out
  | .ObUnOp op a => match resolve_ivar s a with
    | .TyVar _ => .Pending
    | .TyInt i => if op == .OpNot || (op == .OpNeg && signed_int_ty i) then .Solved (pure ()) else .Invalid
    | .TyBool => if op == .OpNot then .Solved (pure ()) else .Invalid
    | _ => .Invalid
  | .ObBinOp op a b out =>
    let t := resolve_ivar s a
    let u := resolve_ivar s b
    if pending_ty t || pending_ty u then .Pending else type_equation (binary_type op t u) out
  | .ObCast a b =>
    let t := resolve_ivar s a
    let u := resolve_ivar s b
    let pending := fun t => match t with
      | Ty.TyPtr _ v => pending_ty v
      | v => pending_ty v
    if pending t || pending u then .Pending else if cast_allowed ge t u then .Solved (pure ()) else .Invalid
  | .ObCopy a _ =>
    let t := clone_probe s (resolve_ivar s a)
    if clone_pending t then .Pending else if copyable ge t then .Solved (pure ()) else .Invalid
  | .ObLitRange neg n suffix a =>
    let t := resolve_ivar s a
    if pending_ty t then .Pending
    else if lit_in_range neg t (.LInt n suffix) then .Solved (pure ()) else .Invalid
  | .ObSum a out => match resolve_ivar s a, resolve_ivar s out with
    | _, .TyVar _ => .Pending
    | t, u =>
      let item := match t with
        | .TyRef _ .Shared t => t
        | t => t
      match item with
      | .TyVar v => if kind_of s v == some .IKInt || t != item then type_equation (some u) item else .Pending
      | _ => if integer_ty u && item == u then .Solved (pure ()) else .Invalid
  | .ObCollect a out => match resolve_ivar s out with
    | .TyVar _ => .Pending
    | .TyLib .Vec u =>
      let t := resolve_ivar s a
      if (unify_ty_fuel (ty_size t + ty_size u + subst_size s + 1) t u s).isSome then type_equation (some t) u else .Invalid
    | _ => .Invalid

def show_obligation (ge : Genv) (s : IState) (ob : Obligation) : String :=
  let sh := fun t => show_ty (resolve_ivar s t)
  -- What rustc accepts, and is not supported here, has no code.
  let supported := fun t => match resolve_ivar s t with
    | .TyAdt p _ => !(p.resolved_path.bind (List.lookup · ge.adt_table)).any (derives .DPartialEq)
    | .TyTuple _ | .TyArray _ _ | .TySlice _ | .TyStr | .TyBox _ | .TyRc _ | .TyUnit | .TyLib _ _ => false
    | _ => true
  match ob with
  | .ObField t _ _ => match resolve_ivar s t with
    | .TyInt _ | .TyBool | .TyChar => s!"E0610: type {sh t} does not have fields"
    | _ => s!"E0609: no such field on type {sh t}"
  | .ObDeref t _ => s!"E0614: type {sh t} cannot be dereferenced"
  | .ObClone t _ => s!"E0599: no method `clone` found for type {sh t}"
  | .ObUnOp _ t => s!"E0600: cannot apply a unary operator to type {sh t}"
  | .ObBinOp op a b _ =>
    if comparison op && !supported a then s!"comparison of values of type {sh a} is not supported"
    else s!"E0369: binary operation on {sh a} and {sh b}"
  | .ObCast a b => match resolve_ivar s a with
    | .TyPtr _ _ => match resolve_ivar s b with
      | .TyPtr _ _ => s!"E0607: cast from {sh a} to {sh b}"
      | _ => s!"E0606: cast from {sh a} to {sh b}"
    | .TyAdt _ _ | .TyTuple _ | .TyUnit | .TyArray _ _ | .TyBox _ | .TyRc _ | .TyLib _ _ => s!"E0605: cast from {sh a} to {sh b}"
    | _ => s!"E0606: cast from {sh a} to {sh b}"
  | .ObCopy t code => s!"{code}: type {sh t} is not `Copy`"
  | .ObLitRange _ n _ t => s!"literal {n} out of range for {sh t}"
  | .ObSum t out | .ObCollect t out =>
    let other := match resolve_ivar s out with
      | .TyAdt p _ => p.resolved_path.any (has_key ge.adt_table)
      | .TyBox _ | .TyRc _ | .TyUnit => (ob matches .ObCollect _ _)
      | _ => false
    if resolve_ivar s out matches .TyVar _ then "E0283: type annotations needed"
    else if other then s!"a value of type {sh out} made of an iterator is not supported"
    else s!"E0277: a value of type {sh out} cannot be made of an iterator over {sh t}"

def defer_i (ob : Obligation) : Infer Unit := modify fun s => { s with obligations := ob :: s.obligations }

def solve_or_defer (ge : Genv) (ob : Obligation) : Infer Unit := do
  let s ← get
  match obligation_step ge s ob with
  | .Pending => defer_i ob
  | .Invalid => throw (show_obligation ge s ob)
  | .Solved action => action

/-- Go through the obligations until a round solves none. -/
def solve_obligations : Nat → Genv → IState → Elab IState
  | 0, _, s => return s
  | k + 1, ge, s => do
    let (_, s') ← (s.obligations.forM (solve_or_defer ge)).run { s with obligations := [] }
    if s'.obligations.length == s.obligations.length then return s' else solve_obligations k ge s'

/-- An integer literal about which nothing is known is an `i32`. -/
def fallback_ints (s : IState) : IState :=
  s.ivar_kinds.foldl (fun state (n, kind) =>
    if kind == .IKInt && (state.ivar_subst.lookup n).isNone
    then { state with ivar_subst := (n, .TyInt .I32) :: state.ivar_subst } else state) s

def fill_annotation (s : IState) : Expr → Expr
  | .mk node ann => .mk node (ann.map (resolve_ivar s))

/-- Lean only: since edition 2024 the type of an expression that does not return is
`!`, if nothing else is known about it. -/
def fallback_diverging (s : IState) : IState :=
  s.diverging.foldl (fun state n => match resolve_ivar state (.TyVar n) with
    | .TyVar w => (bind_ivar w .TyNever state).getD state
    | _ => state) s

/-- The variable that owns a place, or that the reference to it is in. -/
def place_root : Expr → Option Name
  | .mk (.EVar x) _ => some x
  | .mk (.EField e _) _ | .mk (.EIndex e _) _ => place_root e
  | .mk (.EUnOp .OpDeref e) _ => match typeof_expr e with
    | some (.TyPtr _ _) => none
    | _ => place_root e
  | _ => none

/-- The closures between a use of the variable and its declaration. -/
def closures_around (env : LocalTypes) (x : Name) : List Nat :=
  (env.takeWhile (·.1 != x)).filterMap fun (y, _, t) => match y == CLOSURE_MARK, t with
    | true, .TyVar v => some v
    | _, _ => none

/-- A closure that changes what it captures can only be called if it may be changed
itself. -/
def immutable_closure_called (s : IState) : Bool :=
  let direct := s.write_checks.flatMap fun (_, env, e) => ((place_root e).map (closures_around env)).getD []
  let changing := s.closure_calls.foldl (fun (ids : List Nat) _ => (s.closure_calls.flatMap fun (env, x) =>
    if (s.closure_vars.lookup x).any (ids.contains ·.1) then closures_around env x else []) ++ ids) direct
  s.closure_calls.any fun (env, x) => match s.closure_vars.lookup x, env.lookup x with
    | some (id, shared), some (access, _) => changing.contains id && (shared || access != .AccessMut)
    | _, _ => false

/-- The closure that is the value of the expression, and whether it is in an `Rc`. -/
def closure_value : Expr → Option Bool
  | .mk (.EClosure _ _ _ _) _ => some false
  | .mk (.EBoxNew _ e) _ => closure_value e
  | .mk (.ERcNew _ e) _ => (closure_value e).map fun _ => true
  | _ => none

def defer_write (use : WriteUse) (env : LocalTypes) (e : Expr) : Infer Unit :=
  modify fun s => { s with write_checks := (use, env, e) :: s.write_checks }

def finish_inference (ge : Genv) (s : IState) : Elab IState := do
  let solved ← solve_obligations (s.obligations.length + 1) ge s
  let final ← solve_obligations (solved.obligations.length + 1) ge (fallback_ints (fallback_diverging solved))
  if let some ob := final.obligations.head? then
    throw (match ob with
      | .ObSum _ _ | .ObCollect _ _ => show_obligation ge final ob
      | _ => s!"E0282: type annotations needed: {show_obligation ge final ob}")
  for (use, env, e) in final.write_checks.reverse do
    let place := map_expr (fill_annotation final) e
    if ge.late_types then
      if let some why := write_error ge use place then throw why
    else if !(if use == .Compound then compound_writable else assign_writable) env place then
      throw "assignment to a place that is not mutable"
  -- For an instance the borrow checker says this.
  if !ge.late_types && immutable_closure_called final then
    throw "E0596: cannot borrow as mutable a closure that is not mutable, to call it"
  return final

def concrete_slot : Expr → List Bool → Bool
  | .mk node ann, children => children.all id && match ann with
    | none => false
    | some t => mono_annotation node t

/-! ## Inference -/

def infer_int (neg : Bool) (n : Int) (suffix : Option IntTy) : Infer Ty := do
  let t ← match suffix with
    | none => fresh_ivar .IKInt
    | some i => pure (.TyInt i)
  defer_i (.ObLitRange neg n suffix t)
  return t

def infer_lit : Lit → Infer Ty
  | .LInt n suffix => infer_int false n suffix
  | l => lift_i (lit_type none l) "a literal of an unsupported type"

def infer_pat : Nat → Genv → Option Mut → Pat → Ty → Infer LocalTypes
  | 0, _, _, _, _ => throw "fuel"
  | k + 1, ge, mode0, p, t => do
    let sub := infer_pat k ge mode0
    let many := fun (ps : List Pat) (ts : List Ty) => do
      guard_i (ps.length == ts.length) "E0308: wrong number of patterns"
      return ((← (ps.zip ts).mapM fun (q, u) => sub q u).flatten : LocalTypes)
    let ctor := fun (path : PathRef) => do
      let q ← lift_i path.resolved_path "unresolved constructor"
      lift_i (ctor_for ge q (← current_ty t)) "E0308: the pattern is not for a value of this type"
    let actual ← current_ty t
    -- Since edition 2024 what looks through a reference has only plain variables in it.
    let plain : Bool := match p with
      | .PVar .Mut _ | .PAt .Mut _ _ | .PByRef _ _ | .PRef _ _ | .PSlice _ (some (some _, .Mut)) _ => false
      | _ => true
    guard_i (!ge.late_types || mode0.isNone || plain)
      "binding mode: `mut`, `ref` and `&` may only be written when the default binding mode is `move`"
    if structural_pat p && is_ref actual then match actual with
      | .TyRef _ m u => infer_pat k ge (adjust_binding mode0 m) p u
      | _ => throw "unreachable"
    else match p with
    | .PWild => return []
    | .PVar mode (.Local s uid) => return [(.Local s uid, binding_access_of mode, binding_ty mode0 t)]
    | .PByRef mode (.Local s uid) => return [(.Local s uid, .AccessShared, .TyRef none mode t)]
    | .PAt mode (.Local s uid) q =>
      return (.Local s uid, binding_access_of mode, binding_ty mode0 t) :: (← sub q t)
    | .PLit l => do
      unify_ty (← infer_lit l) t
      return []
    | .PRef mode q => do
      let u ← fresh_ivar .IKGeneral
      unify_ty t (.TyRef none mode u)
      sub q u
    | .PTuple ps => do
      let ts ← ps.mapM fun _ => fresh_ivar .IKGeneral
      unify_ty t (.TyTuple ts)
      many ps ts
    | .PCtor path ps => do
      let (fs, ts, out) ← ctor path
      let args ← lift_i (ctor_pattern_args fs ps) "the pattern does not fit the constructor"
      unify_ty out t
      many args ts
    | .PStruct path ps rest => do
      let (fs, ts, out) ← ctor path
      unify_ty t out
      match fs with
      | .FNamed gs => do
        guard_i (distinct (ps.map (·.1)) && (rest || gs.length == ps.length || path.resolved_path.any (is_union ge)))
          "the pattern does not fit the struct"
        return (← ps.mapM fun (n, pat) => do
          sub pat (← lift_i (((gs.map (·.2.1)).zip ts).lookup n) "no such field")).flatten
      | _ => throw "the pattern does not fit the constructor"
    | .POr (q :: qs) => do
      let bs ← sub q t
      let bss ← qs.mapM (sub · t)
      let known := fun (cs : LocalTypes) => cs.mapM fun (n, mode, u) => return (n, mode, ← current_ty u)
      let bs' ← known bs
      if ge.late_types then
        for cs in bss do
          for (n, mode, u) in cs do
            match bs.lookup n with
            | some (mode', v) => do
              guard_i (mode == mode') "E0409: a variable is bound in different ways in the alternatives of a pattern"
              unify_ty u v
            | none => throw "E0408: the alternatives of a pattern bind different variables"
        return bs
      for cs in bss do
        guard_i (same_set (← known cs) bs') "a variable has different types in the alternatives of a pattern"
      return bs
    | .PRange lo _ hi => do
      let u ← fresh_ivar .IKInt
      unify_ty t u
      for l in lo.toList ++ hi.toList do
        unify_ty u (← infer_lit l)
      return []
    | .PSlice before rest after => do
      let (u, v) ← liftM (slice_pattern_types actual (before.length + after.length) rest.isSome)
      let bs ← (before ++ after).mapM (sub · u)
      match rest with
      | some (some (.Local s uid), mode) => do
        if let (.TySlice _, none) := (v, mode0) then throw "E0277: the rest of a slice pattern has no size"
        return (.Local s uid, binding_access_of mode, binding_ty mode0 v) :: bs.flatten
      | _ => return bs.flatten
    | _ => throw "unsupported pattern"

def infer_pattern (ge : Genv) (p : Pat) (t : Ty) : Infer LocalTypes := do
  let u ← current_ty t
  infer_pat (pat_size p + ty_size u + 1) ge none p u

def expect_types {α β} (visit : α → Option Ty → Infer β) (xs : List α) (ts : List Ty) : Infer (List β) := do
  guard_i (xs.length == ts.length) s!"E0061: this function takes {ts.length} arguments but {xs.length} were supplied"
  (xs.zip ts).mapM fun (x, t) => visit x (some t)

def join_branches (ts : List Ty) : Infer Ty := do
  let us ← ts.mapM current_ty
  match us.filter (· != .TyNever) with
  | [] => return .TyNever
  | t :: rest => do
    rest.forM (unify_ty t)
    return t

/-- The target of a cast decides the type of a literal under it, also through
unary operators and the tail of a block. -/
def cast_literal_hint : Expr → Bool
  | .mk (.ELit (.LInt _ none)) _ => true
  | .mk (.EUnOp op e) _ => op != .OpDeref && cast_literal_hint e
  | .mk (.EBlock (.mk _ (some e))) _ => cast_literal_hint e
  | _ => false

/-- The two judgments of inference, one level of fuel below. Lean only: in
`infer_hint_at` the type is only a hint, which the expression need not have. -/
structure Inference where
  infer_node_at : Genv → PathId → LocalTypes → Ty → Expr → Option Ty → Infer Expr
  infer_hint_at : Genv → PathId → LocalTypes → Ty → Expr → Option Ty → Infer Expr := infer_node_at
  infer_body_at : Genv → PathId → LocalTypes → Ty → Blk → Option Ty → Infer (Blk × Ty)

def infer_decl_with (prev : Inference) (ge : Genv) (m : PathId) (f : FnDecl) : Elab FnDecl := do
  let sig := f.sig
  if !sig.gparams.isEmpty || !sig.preds.isEmpty then throw "a generic function in a block"
  let some env := sig.args.mapM fun (p, t) => do pattern_types ge p (← decl_type ge m t)
    | throw "the type of a parameter is not supported"
  let some ret := decl_type ge m (sig.ret.getD .TyUnit) | throw "the type of the result is not supported"
  let (scope, inner) := enter_block ge m f.body
  let (body, s) ← (do
    let (body, t) ← prev.infer_body_at scope inner env.flatten ret f.body (some ret)
    coerce_ty t ret
    return body : Infer Blk).run {}
  let final ← finish_inference scope s
  let typed := map_blk (fill_annotation final) body
  if (fold_blk concrete_slot typed).all id then return .mk f.attrs f.vis sig typed
  else throw "a type of the function is not in the monomorphic fragment"

/-- One expression, in the monomorphic fragment. `ret` is the type of the
result of the function, `want` that of the expression, if it is known. -/
def infer_node (prev : Inference) (ge : Genv) (m : PathId) (env : LocalTypes) (ret : Ty) (e : Expr)
    (want : Option Ty) : Infer Expr :=
  let visit := prev.infer_node_at ge m env ret
  let body := fun bs b expected =>
    let (ge, m) := enter_block ge m b
    prev.infer_body_at ge m (bs ++ env) ret b expected
  let finish := annotate_i want
  let typ := fun e => lift_i (typeof_expr e) "an expression without a type"
  let branches := fun bs b (alt : Option Expr) => do
    let (b', t) ← body bs b (if alt.isNone then some .TyUnit else none)
    let y ← opt_i (visit · none) alt
    let u ← match y with
      | none => pure Ty.TyUnit
      | some e => typ e
    return (b', y, ← join_branches [t, u])
  match e.kind with
  | .ELit l => do finish e.kind (← infer_lit l)
  | .EVar x => do finish e.kind (← lift_i (var_type ge env x) "the type of a name is not known")
  | .EPath p [] => do
    let q ← lift_i p.resolved_path "unresolved path"
    finish e.kind (← lift_i (global_type ge q) "the type of a path is not known")
  | .ECall f [] args => do
    let g ← visit f none
    match ← current_ty (← typ g) with
    | .TyDynFn ts t => do
      let xs ← expect_types visit args ts
      finish (.ECall g [] xs) t
    | t => throw s!"E0618: expected function, found {show_ty t}"
  | .ECtor p [] args => do
    let q ← lift_i p.resolved_path "unresolved constructor"
    let (_, ts, t) ← lift_i (ctor_sig ge q) "unsupported constructor"
    let xs ← expect_types visit args ts
    finish (.ECtor p [] xs) t
  | .EStruct p [] fs => do
    let q ← lift_i p.resolved_path "unresolved struct"
    let (fields, ts, t) ← lift_i (ctor_sig ge q) "unsupported struct"
    match fields with
    | .FNamed gs => do
      guard_i (distinct (fs.map (·.1)) && fs.length == gs.length) "wrong fields in a struct expression"
      let xs ← fs.mapM fun (n, e) => do
        let u ← lift_i (((gs.map (·.2.1)).zip ts).lookup n) "no such field"
        return (n, ← visit e (some u))
      finish (.EStruct p [] xs) t
    | _ => throw "not a struct with named fields"
  | .EMethod e n [] [] _ => do
    guard_i (n == SYM_CLONE) s!"method `{symbol_name ge.symbols n}` is not supported"
    let x ← visit e none
    let t ← typ x
    let u ← fresh_ivar .IKGeneral
    solve_or_defer ge (.ObClone t u)
    finish (.EMethod x n [] [] (some [SYM_CLONE])) u
  | .ETuple es => do
    let xs ← match want with
      | some (.TyTuple ts) => expect_types visit es ts
      | _ => es.mapM (visit · none)
    finish (.ETuple xs) (.TyTuple (← xs.mapM typ))
  | .EField e f => do
    let x ← visit e none
    let t ← typ x
    let u ← fresh_ivar .IKGeneral
    solve_or_defer ge (.ObField t f u)
    finish (.EField x f) u
  | .EBinOp op l r => do
    let expected := if is_logic op then some Ty.TyBool else none
    let x ← visit l expected
    let a ← typ x
    let y ← visit r expected
    let b ← typ y
    if !is_shift op && !is_logic op then unify_ty a b
    let t := if is_logic op || comparison op then .TyBool else a
    defer_i (.ObBinOp op a b t)
    finish (.EBinOp op x y) t
  | .EUnOp .OpNeg (.mk (.ELit (.LInt n suffix)) _) => do
    let t ← infer_int true n suffix
    defer_i (.ObUnOp .OpNeg t)
    finish (.EUnOp .OpNeg (.mk (.ELit (.LInt n suffix)) (some t))) t
  | .EUnOp op e => do
    let x ← visit e none
    let t ← typ x
    let u ← if op == .OpDeref then do
        let u ← fresh_ivar .IKGeneral
        solve_or_defer ge (.ObDeref t u)
        pure u
      else do
        defer_i (.ObUnOp op t)
        pure t
    finish (.EUnOp op x) u
  | .ECast e t => do
    let b ← lift_i (decl_type ge m t) "the target of a cast is not supported"
    let x ← visit e (if integer_ty b && cast_literal_hint e then some b else none)
    defer_i (.ObCast (← typ x) b)
    finish (.ECast x t) b
  | .EBorrow mode e => do
    let x ← visit e (match want with
      | some (.TyRef _ _ u) => some u
      | _ => none)
    finish (.EBorrow mode x) (.TyRef none mode (← typ x))
  | .EIdentity p ts e => do
    guard_i (standard_path ge m p ["std", "convert", "identity"] false && ts.length ≤ 1) "unsupported `identity`"
    let us ← lift_i (ts.mapM (decl_type ge m)) "unsupported type argument"
    let x ← visit e (match us with
      | [u] => some u
      | _ => want)
    finish (.EIdentity p ts x) (← typ x)
  | .EBoxNew path e => do
    let x ← visit e (match want with
      | some (.TyBox t) => some t
      | _ => none)
    finish (.EBoxNew path x) (.TyBox (← typ x))
  | .ERcNew path e => do
    let x ← visit e (match want with
      | some (.TyRc t) => some t
      | _ => none)
    finish (.ERcNew path x) (.TyRc (← typ x))
  | .EPanic _ => do
    guard_i (standard_panic_macro ge m) "`panic!` is not that of std"
    finish e.kind .TyNever
  | .EBlock b => do
    let (b', t) ← body [] b want
    finish (.EBlock b') t
  | .EIf c b alt => do
    let x ← visit c (some .TyBool)
    let (b', y, t) ← branches [] b alt
    finish (.EIf x b' y) t
  | .EIfLet p e b alt => do
    let x ← visit e none
    let bs ← infer_pattern ge p (← typ x)
    let (b', y, t) ← branches bs b alt
    finish (.EIfLet p x b' y) t
  | .EMatch e arms => do
    let x ← visit e none
    let t ← typ x
    let ys ← arms.mapM fun arm => match arm with
      | .mk p g rhs => do
        let bs ← infer_pattern ge p t
        let sub := prev.infer_node_at ge m (bs ++ env) ret
        let guard ← opt_i (sub · (some .TyBool)) g
        let y ← sub rhs none
        return (Arm.mk p guard y, ← typ y)
    let u ← join_branches (ys.map (·.2))
    finish (.EMatch x (ys.map (·.1))) u
  | .EAssign e rhs => do
    let x ← visit e none
    let y ← visit rhs (some (← typ x))
    defer_write .Assign env x
    finish (.EAssign x y) .TyUnit
  | .EAssignOp op e rhs => do
    guard_i (compound_operator op) "not a compound assignment"
    let x ← visit e none
    let t ← typ x
    let y ← visit rhs (if is_shift op then none else some t)
    defer_i (.ObBinOp op t (← typ y) t)
    defer_write .Compound env x
    finish (.EAssignOp op x y) .TyUnit
  | _ => throw "the expression is not in the monomorphic fragment"

/-- Lean only: the type of the loop or the block that a jump goes to, and whether it
is one that has a value. `leave`: the jump is a `break`. -/
def loop_type (env : LocalTypes) (label : Option SymId) (leave : Bool) : Infer (Ty × Bool) := do
  let inside := env.takeWhile (·.1 != CLOSURE_MARK)
  match inside.lookup (match label with
    | none => LOOP_MARK
    | some l => .Raw l) with
  | some (kind, .TyVar v) => do
    if leave then modify fun s => { s with left_loops := v :: s.left_loops }
    else if kind == .AccessUninit then throw "E0696: `continue` of a block that is not a loop"
    return (.TyVar v, kind != .AccessShared)
  | _ => throw (if label.isSome then "E0426: use of undeclared label"
      else if env.length != inside.length then "E0267: jump inside of a closure"
      else "E0268: jump outside of a loop")

/-- The first statement of a block, then the rest with one level less. `norm`
reads the written type of a `let`; `scrutinee` is the value of a `let` as the place that
the pattern needs. -/
def infer_body_with (norm : Genv → PathId → Ty → Infer Ty)
    (scrutinee : Genv → LocalTypes → List Pat → Expr → Infer Expr) (prev : Inference) (ge : Genv) (m : PathId)
    (env : LocalTypes) (ret : Ty) (b : Blk) (want : Option Ty) : Infer (Blk × Ty) :=
  let visit := prev.infer_node_at ge m env ret
  -- A jump, as in `RustLight/Elab/CheckInstance.lean`.
  let jump := fun (leave : Bool) => do
    if ge.late_types then
      let (t, _) ← loop_type env none leave
      if leave then unify_ty .TyUnit t
  match b with
  | .mk [] none => return (.mk [] none, .TyUnit)
  | .mk [] (some e) => do
    let x ← visit e want
    return (.mk [] (some x), ← lift_i (typeof_expr x) "an expression without a type")
  | .mk (s :: ss) tail => do
    let (s', env', abrupt) ← match s with
      | .SLet p ann init => do
        let expected ← opt_i (norm ge m) ann
        let x ← opt_i (visit · expected) init
        let x ← opt_i (scrutinee ge env [p]) x
        let t ← match expected.orElse fun _ => x.bind typeof_expr with
          | some t => pure t
          | none => do
            guard_i ge.late_types "`let` needs a type or a value"
            fresh_ivar .IKGeneral
        if let (.PVar _ y, some shared) := (p, x.bind closure_value) then
          modify fun s => { s with closure_vars := (s.closures.take 1).map (fun id => (y, id, shared)) ++ s.closure_vars }
        let bs ← infer_pattern ge p t
        let abrupt := ge.late_types && x.any fun x => typeof_expr x == some .TyNever
        pure (Stmt.SLet p ann x, uninitialized_bindings x bs ++ env, abrupt)
      | .SExpr e semi => do
        let x ← visit e (if ge.late_types && !semi then some .TyUnit else none)
        pure (.SExpr x semi, after_assignment x env, typeof_expr x == some .TyNever)
      | .SReturn e => do
        guard_i (e.isSome || (← current_ty ret) == .TyUnit) "E0069: `return;` in a function that has a result"
        pure (.SReturn (← opt_i (visit · (some ret)) e), env, true)
      | .SLocalFn f =>
        if ge.late_types then pure (.SLocalFn f, env, false)
        else do pure (.SLocalFn (← liftM (infer_decl_with prev ge m f)), env, false)
      | .SBreak => do
        jump true
        pure (.SBreak, env, true)
      | .SContinue => do
        jump false
        pure (.SContinue, env, true)
      | .SLocalItem _ => pure (s, env, false)
      | .SLetElse _ _ _ _ => throw "`let else` before names are resolved"
    let (b, u) ← prev.infer_body_at ge m env' ret (.mk ss tail) want
    return (.mk (s' :: b.stmts) b.tail, if abrupt then .TyNever else u)

def no_inference : Inference where
  infer_node_at := fun _ _ _ _ _ _ => throw "fuel"
  infer_body_at := fun _ _ _ _ _ _ => throw "fuel"

def inference_fuel : Nat → Inference
  | 0 => no_inference
  | k + 1 =>
    let prev := inference_fuel k
    let norm := fun ge m t => lift_i (decl_type ge m t) "the type of a `let` is not supported"
    { infer_node_at := infer_node prev, infer_body_at := infer_body_with norm (fun _ _ _ x => pure x) prev }

def infer_fn (ge : Genv) (m : PathId) (f : FnDecl) : Elab FnDecl :=
  infer_decl_with (inference_fuel (body_fuel (blk_size f.body))) ge m f

def infer_leaf (ge : Genv) (m : PathId) : Item → Elab Item
  | .IFn f => return .IFn (← infer_fn ge m f)
  | .IConst v n t e => do
    let some u := decl_type ge m t | throw "the type of a constant is not supported"
    let (x, s) ← ((inference_fuel (body_fuel (expr_size e))).infer_node_at ge m [] u e (some u)).run {}
    let final ← finish_inference ge s
    let typed := map_expr (fill_annotation final) x
    if fold_expr concrete_slot typed then return .IConst v n t typed
    else throw "a type of the constant is not in the monomorphic fragment"
  | .IImpl a [] none t [] fs => return .IImpl a [] none t [] (← fs.mapM (infer_fn ge m))
  | i => if wf_mono_item i then return i else throw "the item is not in the monomorphic fragment"

mutual

def infer_item (ge : Genv) (m : PathId) : Item → Elab Item
  | .IMod v n (some xs) => return .IMod v n (some (← infer_items ge (m ++ [n]) xs))
  | .IAttributed attrs x => return .IAttributed attrs (← infer_item ge m x)
  | .IModuleLints lints xs => return .IModuleLints lints (← infer_items ge m xs)
  | i => infer_leaf ge m i

def infer_items (ge : Genv) (m : PathId) : List Item → Elab (List Item)
  | [] => return []
  | i :: is => return (← infer_item ge m i) :: (← infer_items ge m is)

end

def infer_crate (ge : Genv) (c : Crate) : Elab Crate := do
  let ms ← c.modules.mapM fun (md : Module) => do
    let items ← infer_items ge md.path md.items
    return ({ md with items := items } : Module)
  return { c with modules := ms }

/-! ## Checking

Every expression has a type; it is checked against those of its parts. -/

def accepts (expected actual : Ty) : Bool := actual == expected || actual == .TyNever

def has_type (e : Expr) (t : Ty) : Bool := match typeof_expr e with
  | some u => accepts t u
  | none => false

def call_types : List Expr → List Ty → Bool
  | [], [] => true
  | e :: es, t :: ts => has_type e t && call_types es ts
  | _, _ => false

def stmt_flow : Stmt → Bool
  | .SReturn _ => true
  | .SExpr e _ => typeof_expr e == some .TyNever
  | _ => false

def block_type : Blk → Option Ty
  | .mk ss tail =>
    if ss.any stmt_flow then some .TyNever
    else match tail with
      | none => some .TyUnit
      | some e => typeof_expr e

def block_accepts (b : Blk) (t : Ty) : Bool := match block_type b with
  | some u => accepts t u
  | none => false

def annotated_rule (ge : Genv) (m : PathId) (env : LocalTypes) (k : EKind) (t : Ty) : Bool :=
  let signed := fun u => match u with
    | Ty.TyInt i => signed_int_ty i
    | _ => false
  match k with
  | .ELit l => lit_type (some t) l == some t
  | .EVar x => var_type ge env x == some t
  | .EPath p ts => ts.isEmpty && p.resolved_path.bind (global_type ge) == some t
  | .ETuple xs => (xs.mapM typeof_expr).map .TyTuple == some t
  | .ECall f ts args => ts.isEmpty && match typeof_expr f with
      | some (.TyDynFn ps u) => t == u && call_types args ps
      | _ => false
  | .ECtor p ts xs => ts.isEmpty && match p.resolved_path.bind (ctor_sig ge) with
      | some (.FTuple _, us, u) => u == t && call_types xs us
      | some (.FUnit, [], u) => u == t && xs.isEmpty
      | _ => false
  | .EStruct p ts fs => ts.isEmpty && match p.resolved_path.bind (ctor_sig ge) with
      | some (.FNamed gs, us, u) => u == t && distinct (fs.map (·.1)) && fs.length == gs.length &&
          fs.all fun (n, e) => match ((gs.map (·.2.1)).zip us).lookup n with
            | none => false
            | some v => has_type e v
      | _ => false
  | .EField e f => (typeof_expr e).bind (project_ty ge · f) == some t
  | .EUnOp op e => match typeof_expr e with
      | some u => match op with
        | .OpDeref => deref_type u == some t
        | .OpNot => u == t && (integer_ty u || u == .TyBool)
        | .OpNeg => u == t && signed u
      | none => false
  | .EBinOp op l r => match typeof_expr l, typeof_expr r with
      | some a, some b => binary_type op a b == some t
      | _, _ => false
  | .ECast e u => decl_type ge m u == some t && integer_ty t && match typeof_expr e with
      | some a => integer_ty a || a == .TyBool
      | none => false
  | .EBorrow mode e => (typeof_expr e).map (.TyRef none mode) == some t
  | .EMethod e n ts args target => n == SYM_CLONE && ts.isEmpty && args.isEmpty && target == some [SYM_CLONE] &&
      (typeof_expr e).bind (clone_result ge) == some t
  | .EBoxNew path e => standard_new ge m path .CBox && (typeof_expr e).map .TyBox == some t
  | .ERcNew path e => standard_new ge m path .CRc && (typeof_expr e).map .TyRc == some t
  | .EIdentity p ts e => typeof_expr e == some t && standard_path ge m p ["std", "convert", "identity"] false &&
      match ts with
        | [] => true
        | [u] => decl_type ge m u == some t
        | _ => false
  | .EPanic _ => standard_panic_macro ge m && t == .TyNever
  | .EBlock b => block_type b == some t
  | .EIf c b alt => has_type c .TyBool && block_accepts b t && match alt with
      | none => t == .TyUnit
      | some e => has_type e t
  | .EIfLet _ _ b alt => block_accepts b t && match alt with
      | none => t == .TyUnit
      | some e => has_type e t
  | .EMatch _ arms => !arms.isEmpty && arms.all fun arm => match arm with
      | .mk _ _ body => has_type body t
  | .EAssign e rhs => t == .TyUnit && assign_writable env e && match typeof_expr e with
      | some u => has_type rhs u
      | none => false
  | .EAssignOp op e rhs => t == .TyUnit && compound_operator op && compound_writable env e &&
      match typeof_expr e, typeof_expr rhs with
        | some u, some v => binary_type op u v == some u
        | _, _ => false
  | _ => false

/-- The parameters and the type of the result of a function declaration, and
then its body. -/
def check_decl_with (test : Genv → PathId → LocalTypes → Ty → List Stmt → Option Expr → Bool) (ge : Genv)
    (m : PathId) (f : FnDecl) : Bool :=
  let sig := f.sig
  sig.gparams.isEmpty && sig.preds.isEmpty &&
    match sig.args.mapM (fun (p, t) => do pattern_types ge p (← decl_type ge m t)),
        decl_type ge m (sig.ret.getD .TyUnit) with
    | some bs, some ret =>
      let (ge, m) := enter_block ge m f.body
      test ge m bs.flatten ret f.body.stmts f.body.tail && block_accepts f.body ret
    | _, _ => false

mutual

def check_expr (fuel : Nat) (ge : Genv) (m : PathId) (env : LocalTypes) (ret : Ty) (e : Expr) : Bool :=
  match fuel with
  | 0 => false
  | k + 1 =>
    let check := fun e => check_expr k ge m env ret e
    let block := fun (bs : LocalTypes) (b : Blk) =>
      let (ge, m) := enter_block ge m b
      check_stmts k ge m (bs ++ env) ret b.stmts b.tail
    (match typeof_expr e with
      | none => false
      | some t => annotated_rule ge m env e.kind t) &&
    match e.kind with
    | .ETuple es | .ECtor _ _ es => es.all check
    | .EStruct _ _ fs => fs.all fun (_, e) => check e
    | .EUnOp .OpNeg (.mk (.ELit (.LInt n suffix)) inner_ann) => match typeof_expr e with
      | some (.TyInt i) => inner_ann == some (.TyInt i) && lit_in_range true (.TyInt i) (.LInt n suffix)
      | _ => false
    | .EField e _ | .EUnOp _ e | .ECast e _ | .EBorrow _ e | .EMethod e _ _ _ _ | .EBoxNew _ e | .ERcNew _ e
    | .EIdentity _ _ e => check e
    | .EBinOp _ a b | .EAssign a b | .EAssignOp _ a b => check a && check b
    | .ECall f _ args => check f && args.all check
    | .EBlock b => block [] b
    | .EIf e b alt => check e && block [] b && alt.all check
    | .EIfLet p e b alt => check e && alt.all check && match (typeof_expr e).bind (pattern_types ge p) with
      | none => false
      | some bs => block bs b
    | .EMatch e arms => check e && match typeof_expr e with
      | none => false
      | some u => arms.all fun arm => match arm with
        | .mk p g body => match pattern_types ge p u with
          | none => false
          | some bs =>
            let sub := fun e => check_expr k ge m (bs ++ env) ret e
            sub body && g.all fun c => sub c && has_type c .TyBool
    | _ => true
termination_by structural fuel

def check_stmts (fuel : Nat) (ge : Genv) (m : PathId) (env : LocalTypes) (ret : Ty) (ss : List Stmt)
    (tail : Option Expr) : Bool :=
  match fuel with
  | 0 => false
  | k + 1 =>
    let check := fun e => check_expr k ge m env ret e
    match ss with
    | [] => tail.all check
    | s :: ss =>
      let next := fun (bs : LocalTypes) => check_stmts k ge m (bs ++ env) ret ss tail
      match s with
      | .SLet p a init =>
        let expected := match a with
          | none => init.bind typeof_expr
          | some t => decl_type ge m t
        match expected with
        | none => false
        | some t => init.all (fun e => check e && has_type e t) && match pattern_types ge p t with
          | some bs => next (uninitialized_bindings init bs)
          | none => false
      | .SExpr e _ => check e && check_stmts k ge m (after_assignment e env) ret ss tail
      | .SReturn none => ret == .TyUnit && next []
      | .SReturn (some x) => check x && has_type x ret && next []
      | .SLocalFn f => check_decl_with (fun ge m env ret ss tail => check_stmts k ge m env ret ss tail) ge m f && next []
      | _ => false
termination_by structural fuel

end

def check_fn (ge : Genv) (m : PathId) (f : FnDecl) : Bool :=
  check_decl_with (check_stmts (body_fuel (blk_size f.body))) ge m f

def check_item (ge : Genv) (m : PathId) : Item → Bool
  | .IFn f => check_fn ge m f
  | .IConst _ _ t e => match decl_type ge m t with
    | none => false
    | some u => check_expr (body_fuel (expr_size e)) ge m [] u e && has_type e u
  | .IMod _ _ (some _) => false
  | .IImpl _ gs tr t ws fs => gs.isEmpty && tr.isNone && wf_mono_ty t && ws.isEmpty && fs.all (check_fn ge m)
  | i => wf_mono_item i

def check_module (ge : Genv) (md : Module) : Bool :=
  wf_mono_items md.items && (module_items md).all fun (q, i) => check_item ge q i

/-- Inference followed by the check: a crate of the monomorphic fragment, whose
names are resolved, with the type of every expression. -/
def elaborate_crate (ge : Genv) (c : Crate) : Elab Crate := do
  let c' ← infer_crate ge c
  if !same_surface c c' then throw "inference has changed the source"
  if c'.modules.all (check_module ge) then return c' else throw "the result of inference does not check"

end RustLight
