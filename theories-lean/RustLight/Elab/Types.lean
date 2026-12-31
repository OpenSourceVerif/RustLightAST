import RustLight.Elab.Resolve

/-!
# What types say

The first part of `theories/elab/RL_Typing.thy`: what is known without inference. The types that are
written, type arguments, signatures, fields, patterns, operators, what can be copied and cloned, and
what may be written.

Lean only: raw pointers, the types of the standard library, slice patterns, and for a function that
is elaborated for its type arguments (`Genv.late_types`) more exact rules on what may be written,
with the error codes of rustc.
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
  | .PTuple _ | .PCtor _ _ | .PStruct _ _ _ | .PLit _ | .PRange _ _ _ | .PSlice _ _ _ | .PTyped _ _ => true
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
`BorrowCheck/Moves.lean`, as in rustc. -/
def write_error (ge : Genv) (use : WriteUse) (e : Expr) : Option String :=
  if use == .Borrow || place_expr ge e then none
  else some (if use == .Assign then "E0070: invalid left-hand side of an assignment"
    else "E0067: invalid left-hand side of an assignment")

end RustLight
