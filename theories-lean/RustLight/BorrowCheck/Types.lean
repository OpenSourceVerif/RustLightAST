import RustLight.Program.Collect

/-!
# Types with regions

The borrow checker follows the one of rustc (NLL); Isabelle has no counterpart
to this folder. An elaborated type has no lifetimes, so the checker has types of
its own: every reference in them has a region, the set of points of the body
where the reference may still be used. Regions are variables, and `BorrowCheck/Loans.lean`
solves for them.
-/

namespace RustLight.BorrowCheck

/-- `Free 0` is `'static`. `Bound i` belongs to a signature: every call replaces
it by a new variable. -/
inductive Region
  | Free (i : Nat)
  | Bound (i : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

def static : Region := .Free 0

/-- How a callable is used. `mode`: its body gets it by `&`, by `&mut` or by
value; `outlives` relates the regions of the signature; `pointer`: it is a function
pointer; `dynamic`: it is a written `dyn Fn`, `dyn FnMut` or `dyn FnOnce`; `drops`: its drop
uses what is captured. `code` is the error if it is wanted as something that is called in
another way. -/
structure Callable where
  mode : Option Mut := some .Shared
  copy : Bool := true
  arity : Nat := 0
  outlives : List (Region × Region) := []
  pointer : Bool := false
  dynamic : Bool := false
  drops : Bool := true
  code : String := "E0525"
  deriving Repr, BEq, Inhabited

/-- The head of a type. `Plain` has no parts. The parts of `Fn` are the result,
the arguments and what is captured; with a region it is a `dyn Fn`, whose
captures are not known. `Param` is a type parameter in the body of a generic
function: `copy` is what its bounds say, the part is the type it stands for. `Lib` is
a type of the standard library; the guards of a `RefCell` have a region. -/
inductive Con
  | Plain (t : Ty)
  | Ref (m : Mut)
  | Ptr (m : Mut)
  | Box | Rc | Phantom | Tuple | Array (n : Nat) | Slice
  | Lib (k : LibTy)
  | Adt (p : PathId)
  | Fn (f : Callable)
  | Param (copy : Bool)
  deriving Repr, BEq, Inhabited

/-- A type: its head, the regions of the head, the parts. -/
inductive RTy
  | mk (con : Con) (regions : List Region) (parts : List RTy)
  deriving Repr, BEq, Inhabited

def RTy.con : RTy → Con | .mk c _ _ => c
def RTy.own_regions : RTy → List Region | .mk _ rs _ => rs
def RTy.parts : RTy → List RTy | .mk _ _ ts => ts

def container_con : ContainerKind → Con
  | .CBox => .Box
  | .CRc => .Rc
  | .CPhantom => .Phantom

def plain (t : Ty) : RTy := .mk (.Plain t) [] []
def ref_to (r : Region) (m : Mut) (t : RTy) : RTy := .mk (.Ref m) [r] [t]

def is_never (t : RTy) : Bool := t.con == .Plain .TyNever

/-- The type a type parameter stands for. -/
def strip : RTy → RTy
  | .mk (.Param _) _ [t] => strip t
  | t => t

/-! ## Regions of a type -/

mutual

/-- Every region, also those bound in the type of a callable. -/
def all_regions : RTy → List Region
  | .mk _ rs ts => rs ++ all_regions_list ts

def all_regions_list : List RTy → List Region
  | [] => []
  | t :: ts => all_regions t ++ all_regions_list ts

end

/-- The region variables of a type. -/
def free_regions (t : RTy) : List Nat :=
  (all_regions t).filterMap fun
    | .Free i => some i
    | .Bound _ => none

mutual

/-- Another region for every region. -/
def map_regions {m : Type → Type} [Monad m] (f : Region → m Region) : RTy → m RTy
  | .mk c rs ts => return .mk c (← rs.mapM f) (← map_regions_list f ts)

def map_regions_list {m : Type → Type} [Monad m] (f : Region → m Region) : List RTy → m (List RTy)
  | [] => return []
  | t :: ts => return (← map_regions f t) :: (← map_regions_list f ts)

end

mutual

/-- The same for the regions a signature binds: not those in the types of the
callables in it, which bind their own. -/
def map_bound {m : Type → Type} [Monad m] (f : Region → m Region) : RTy → m RTy
  | .mk (.Fn c) rs ts => return .mk (.Fn c) (← rs.mapM f) ts
  | .mk c rs ts => return .mk c (← rs.mapM f) (← map_bound_list f ts)

def map_bound_list {m : Type → Type} [Monad m] (f : Region → m Region) : List RTy → m (List RTy)
  | [] => return []
  | t :: ts => return (← map_bound f t) :: (← map_bound_list f ts)

end

/-! ## Reading a type -/

/-- What the names in a written type stand for. `elaborated`: the type is not written, and
`TyDynFn` in it may be the type of a closure. -/
structure TyEnv where
  ge : Genv
  elaborated : Bool := false
  module : PathId := []
  types : List (TyvarId × RTy) := []
  self : Option RTy := none
  lifetimes : List (SymId × Region) := []
  deriving Inhabited

def lifetime_formals (gs : List Gparam) : List SymId :=
  gs.filterMap fun
    | .GPLifetime (.LtNamed s) => some s
    | _ => none

/-- The lifetimes among the arguments of a type. -/
def lifetime_args (ts : List Ty) : List Lt :=
  ts.filterMap fun
    | .TyLifetime l => some l
    | _ => none

def type_args_of (ts : List Ty) : List Ty :=
  ts.filter fun
    | .TyLifetime _ => false
    | _ => true

/-- A type of the library by its path in `std`, for that many type arguments. -/
def library_con (names : List String) (parts : Nat) : Option Con :=
  match library_type names (.replicate parts .TyUnit) with
  | some (.TyBox _) => some .Box
  | some (.TyRc _) => some .Rc
  | some (.TyPhantom _) => some .Phantom
  | some (.TyLib k _) => some (.Lib k)
  | _ => none

/-- The number of regions that a type of the library has. -/
def lib_regions : Con → Nat
  | .Lib .Ref | .Lib .RefMut => 1
  | _ => 0

/-- The regions bound by the type of a callable get their numbers. -/
def number_bound (ts : List RTy) : List RTy × Nat :=
  (map_bound_list (m := StateM Nat) (fun
    | .Bound _ => modifyGet fun n => (.Bound n, n + 1)
    | r => pure r) ts).run 0

/-- The type has an implementation of `Drop`. -/
def has_drop_impl (ge : Genv) (p : PathId) : Bool := written_impl ge ["ops", "Drop"] p

/-- `Typing.instantiated_type` with regions. `anon` is for a lifetime that is not
written, `object` for the one of a `dyn Fn` that is not behind a reference. A
type that has no meaning, which elaboration does not leave, has no regions. -/
def read_ty {m : Type → Type} [Monad m] (anon object : m Region) : Nat → TyEnv → m Region → Ty → m RTy
  | 0, _, _, t => return plain t
  | k + 1, env, here, written => do
    let ge := env.ge
    let sub := read_ty anon object k env object
    let named := fun (l : Option Lt) => match l with
      | some .LtStatic => pure static
      | some (.LtNamed s) => match env.lifetimes.lookup s with
        | some r => pure r
        | none => anon
      | _ => anon
    let one := fun (c : Con) (u : Ty) => do return RTy.mk c [] [← sub u]
    let t := (resolve_written_primitive ge env.module written).getD written
    match t with
    | .TySelf => match env.self, ge.self_type with
      | some u, _ => return u
      | none, some u => sub u
      | none, none => return plain t
    | .TyVar i => return (env.types.lookup i).getD (plain t)
    | .TyRef l mode u => do
      let r ← named l
      return ref_to r mode (← read_ty anon object k env (pure r) u)
    | .TyBox u => one .Box u
    | .TyRc u => one .Rc u
    | .TyPhantom u => one .Phantom u
    | .TyContainer p kind u =>
      if is_container ge env.module p kind then one (container_con kind) u else sub (.TyAdt (source_path p) [u])
    | .TyPtr mode u => one (.Ptr mode) u
    | .TyLib kind u => return .mk (.Lib kind) (← (List.replicate (lib_regions (.Lib kind)) anon).mapM id) [← sub u]
    | .TyTuple ts => return .mk .Tuple [] (← ts.mapM sub)
    | .TyArray u n => one (.Array n) u
    | .TyArrayOf u n =>
      let parameter := match n with
        | .TyAdt ⟨[v], _⟩ [] => match (env.types.lookup v).map strip with
          | some (.mk (.Plain (.TyConst k)) _ _) => some k
          | _ => none
        | _ => none
      one (.Array ((parameter.orElse fun _ => (const_length ge env.module n).toOption).getD 0)) u
    | .TySlice u => one .Slice u
    | .TyDynFn us u | .TyFn _ us u => do
      let ts := callable_args us
      -- The lifetimes that are not written belong to the type of the callable.
      let inner := read_ty (m := Id) (.Bound 0) static k env static
      let (args, n) := number_bound (ts.map inner)
      let ret := read_ty (m := Id) (if n == 1 then .Bound 0 else .Bound n) static k env static u
      if t matches .TyFn _ _ _ then return .mk (.Fn { arity := ts.length, pointer := true }) [] (ret :: args)
      let region ← match us.find? (· matches .TyLifetime _) with
        | some (.TyLifetime l) => named (some l)
        | _ => here
      let known := env.elaborated && (callable_code us).isSome
      return .mk (.Fn {
        mode := callable_mode us, arity := ts.length, dynamic := !known, copy := known && builtin_copy ge t
        drops := !known || type_needs_drop ge (has_drop_impl ge ·.path) (type_fuel ge t) t }) [region] (ret :: args)
    | .TyAdt p ts => do
      let local_arg := match p.written_path, ts, p.resolved_path with
        | [n], [], none => env.types.lookup n
        | _, _, _ => none
      if let some u := local_arg then return u
      let us ← (type_args_of ts).mapM sub
      let given := (lifetime_args ts).map some
      let found := p.resolved_path.orElse fun _ => lookup_path ge (type_namespace ge) env.module p.written_path
      let names := if found.isSome then none else std_item ge env.module p.written_path
      if let some c := names.bind (library_con · us.length) then
        return .mk c (← (List.range (lib_regions c)).mapM fun i => named (given.getD i none)) us
      match found.orElse fun _ => names.bind (std_path ge) with
      | none => return plain ((const_length ge env.module (.TyAdt p [])).toOption.elim t .TyConst)
      | some q => do
        let gs := match ge.alias_table.lookup q with
          | some _ => (ge.alias_params.lookup q).getD []
          | none => ((ge.adt_table.lookup q).map adt_formals).getD []
        let formals := lifetime_formals gs
        let rs ← (formals.zipIdx).mapM fun (_, i) => named (given.getD i none)
        match ge.alias_table.lookup q with
        | some u => do
          let inside : TyEnv := {
            ge, module := q.dropLast, types := (formal_ids gs).zip us, lifetimes := formals.zip rs }
          read_ty anon object k inside here u
        | none => return .mk (.Adt q) rs us
    | _ => return plain t

def read_fuel (ge : Genv) (t : Ty) : Nat := 2 * ty_size t + alias_sizes ge + 1

/-! ## Structs and enums -/

/-- The constructors of a type, each with the name of the variant. -/
def adt_ctors (ge : Genv) (p : PathId) : List (Option SymId × PathId) :=
  match ge.adt_table.lookup p with
  | some (.IEnum _ _ _ _ _ vs) => vs.map fun (n, _) => (some n, p ++ [n])
  | some _ => [(none, p)]
  | none => []

/-- The fields of the constructor `p` of a type with these regions and parts. -/
def ctor_fields (ge : Genv) (p : PathId) (rs : List Region) (ts : List RTy) : List (Member × RTy) :=
  match ge.ctor_table.lookup p with
  | none => []
  | some (adt, fs) =>
    let gs := ((ge.adt_table.lookup adt).map adt_formals).getD []
    let env : TyEnv := {
      ge, module := adt.dropLast, types := (formal_ids gs).zip ts, lifetimes := (lifetime_formals gs).zip rs }
    let read := fun t => read_ty (m := Id) static static (read_fuel ge t) env static t
    match fs with
    | .FUnit => []
    | .FTuple us => us.zipIdx.map fun ((_, t), i) => (.TupleIdx i, read t)
    | .FNamed us => us.map fun (_, n, t) => (.NamedField n, read t)

/-! ## Variance -/

/-- How a type depends on a region: the longer the region, the smaller (`co`) or
the greater (`contra`) the type. With both, two types only fit if the regions are
the same. -/
structure Variance where
  co : Bool := false
  contra : Bool := false
  deriving Repr, BEq, Inhabited

def covariant : Variance := { co := true }
def contravariant : Variance := { contra := true }
def invariant : Variance := { co := true, contra := true }

def Variance.join (a b : Variance) : Variance := ⟨a.co || b.co, a.contra || b.contra⟩

/-- A part with the variance `b` in a part with the variance `a`. -/
def Variance.comp (a b : Variance) : Variance :=
  ⟨(a.co && b.co) || (a.contra && b.contra), (a.co && b.contra) || (a.contra && b.co)⟩

/-- For every struct and enum, the variance of its lifetimes and of its type
parameters. -/
abbrev Variances := List (PathId × List Variance × List Variance)

/-- The variances of the regions and of the parts of a type. -/
def variances (vt : Variances) (c : Con) (regions parts : Nat) : List Variance × List Variance :=
  match c with
  | .Ref .Mut | .Lib .RefMut => ([covariant], [invariant])
  | .Ptr .Mut | .Lib .Cell | .Lib .UnsafeCell | .Lib .RefCell => ([], [invariant])
  | .Adt p => (vt.lookup p).getD (.replicate regions covariant, .replicate parts covariant)
  | .Fn f => ([covariant], covariant :: .replicate f.arity contravariant ++ .replicate (parts - f.arity - 1) covariant)
  | _ => (.replicate regions covariant, .replicate parts covariant)

mutual

/-- The regions and the type parameters in a type, with their variance. A type
parameter is `plain (TyVar v)` here. -/
def occurrences (vt : Variances) (v : Variance) : RTy → List ((Region ⊕ TyvarId) × Variance)
  | .mk c rs ts =>
    let (vs, ws) := variances vt c rs.length ts.length
    let here := match c with
      | .Plain (.TyVar n) => [(.inr n, v)]
      | _ => []
    here ++ (rs.zip vs).map (fun (r, w) => (.inl r, v.comp w)) ++ occurrences_list vt v ws ts

def occurrences_list (vt : Variances) (v : Variance) : List Variance → List RTy → List ((Region ⊕ TyvarId) × Variance)
  | w :: ws, t :: ts => occurrences vt (v.comp w) t ++ occurrences_list vt v ws ts
  | _, _ => []

end

def variance_round (ge : Genv) (vt : Variances) : Variances :=
  ge.adt_table.map fun (p, item) =>
    let gs := adt_formals item
    let rs := (lifetime_formals gs).zipIdx.map fun (_, i) => Region.Free (i + 1)
    let ns := formal_ids gs
    let found := (adt_ctors ge p).flatMap fun (_, q) =>
      (ctor_fields ge q rs (ns.map fun n => plain (.TyVar n))).flatMap fun (_, t) => occurrences vt covariant t
    let total := fun key => (found.filter (·.1 == key)).foldl (fun v (_, w) => v.join w) {}
    (p, rs.map (total <| .inl ·), ns.map (total <| .inr ·))

/-- The least solution. A round that changes something adds to a variance. -/
def solve_variances (ge : Genv) : Nat → Variances → Variances
  | 0, vt => vt
  | k + 1, vt =>
    let next := variance_round ge vt
    if next == vt then vt else solve_variances ge k next

def variance_table (ge : Genv) : Variances :=
  let formals := fun (item : Item) => (adt_formals item).map fun _ => ({} : Variance)
  let start := ge.adt_table.map fun (p, i) =>
    (p, .replicate (lifetime_formals (adt_formals i)).length {}, .replicate (formal_ids (adt_formals i)).length {})
  solve_variances ge (2 * (ge.adt_table.flatMap fun (_, i) => formals i).length + 1) start

/-! ## Subtyping -/

/-- The first region outlives the second. -/
abbrev Outlives := Region × Region

def relate_regions (v : Variance) (r s : Region) : List Outlives :=
  match r, s with
  | .Free _, .Free _ => (if v.co then [(r, s)] else []) ++ (if v.contra then [(s, r)] else [])
  | _, _ => []

def same_shape : Con → Con → Bool
  | .Array _, .Slice | .Array _, .Array _ | .Fn _, .Fn _ | .Ptr _, .Ptr _ => true
  | c, d => c == d

mutual

/-- What it takes that a value of the first type is one of the second. Types that
do not fit, which elaboration does not leave, take nothing. -/
def relate (vt : Variances) (v : Variance) : RTy → RTy → List Outlives
  | .mk (.Param _) _ ts, b => relate_parts vt v [covariant] ts (match b with
    | .mk (.Param _) _ us => us
    | _ => [b])
  -- `&mut (dyn FnMut() + 'a)` becomes one with a shorter lifetime by a coercion.
  | .mk (.Ref .Mut) rs [.mk (.Fn f) [r] ts], .mk (.Ref .Mut) ss [.mk (.Fn g) [s] us] =>
    (rs.zip ss).flatMap (fun (r, s) => relate_regions v r s) ++ relate_regions v r s ++
      if f.arity == g.arity then relate_parts vt (v.comp invariant) (.replicate ts.length covariant) ts us else []
  | .mk c rs ts, b =>
    let u := strip b
    if !same_shape c u.con then []
    else
      let (vs, ws) := variances vt c rs.length ts.length
      let captured := match c, u.con, u.own_regions with
        | .Fn _, .Fn _, [r] => if rs.isEmpty then
            (all_regions_list (ts.drop u.parts.length)).flatMap (relate_regions covariant · r) else []
        | _, _, _ => []
      captured ++ ((rs.zip u.own_regions).zip vs).flatMap (fun ((r, s), w) => relate_regions (v.comp w) r s)
        ++ relate_parts vt v ws ts u.parts

def relate_parts (vt : Variances) (v : Variance) : List Variance → List RTy → List RTy → List Outlives
  | w :: ws, t :: ts, u :: us => relate vt (v.comp w) t u ++ relate_parts vt v ws ts us
  | _, _, _ => []

end

mutual

/-- A closure in the first type stands where the second type has a `dyn Fn` or the like, and
is not called in this way: the closure, and the name of the trait. -/
def wrong_mode : RTy → RTy → Option (Callable × String)
  | .mk (.Param _) _ ts, b => wrong_modes ts [strip b]
  | .mk c _ ts, b => match c, strip b with
    | .Fn f, .mk (.Fn g) _ _ =>
      if !f.dynamic && g.dynamic && !mode_serves f.mode g.mode then some (f, callable_trait g.mode) else none
    | c, .mk d _ us => if same_shape c d then wrong_modes ts us else none

def wrong_modes : List RTy → List RTy → Option (Callable × String)
  | t :: ts, u :: us => (wrong_mode t u).orElse fun _ => wrong_modes ts us
  | _, _ => none

end

mutual

/-- The type of a variable: what the closures in it do is not looked at again. -/
def of_variable : RTy → RTy
  | .mk c rs ts => .mk (match c with
    | .Fn f => .Fn { f with code := if f.code == "E0277" then f.code else "E0525" }
    | c => c) rs (of_variables ts)

def of_variables : List RTy → List RTy
  | [] => []
  | t :: ts => of_variable t :: of_variables ts

end

/-! ## Copies and drops -/

mutual

/-- `Instances.builtin_copy`. -/
def is_copy (ge : Genv) : RTy → Bool
  | .mk c _ ts => match c with
    | .Plain t => t != .TyStr
    | .Ref m => m == .Shared
    | .Phantom | .Ptr _ | .Lib .NonNull | .Lib .Layout => true
    | .Tuple | .Array _ | .Lib .MaybeUninit | .Lib .ManuallyDrop => are_copy ge ts
    | .Adt p => match copy_impl ge p with
      | some of_args => !of_args || are_copy ge ts
      | none => false
    | .Fn f => f.copy
    | .Param copy => copy
    | .Box | .Rc | .Slice | .Lib _ => false

def are_copy (ge : Genv) : List RTy → Bool
  | [] => true
  | t :: ts => is_copy ge t && are_copy ge ts

end

/-- What the drop of a value uses: the regions that must not have ended; `none` if
nothing happens. -/
abbrev DropUse := Option (List Nat)

def DropUse.join : DropUse → DropUse → DropUse
  | none, x | x, none => x
  | some rs, some ss => some (rs ++ ss)

/-- The drop of a value of this type. The fuel bounds the depth of the type, and
`seen` has the structs and enums around this place, whose drop is that of the
other parts. A field that is a closure is taken for one whose drop does nothing. -/
def drop_use (ge : Genv) : Nat → List PathId → RTy → DropUse
  | 0, _, _ => some []
  | k + 1, seen, .mk c rs ts =>
    let all := fun seen (us : List RTy) => (us.map (drop_use ge k seen)).foldl DropUse.join none
    match c with
    | .Plain _ | .Ref _ | .Ptr _ | .Phantom => none
    | .Lib .MaybeUninit | .Lib .ManuallyDrop | .Lib .NonNull | .Lib .Layout => none
    | .Box | .Rc | .Lib .Vec => some ((all seen ts).getD [])
    | .Lib .Weak => some []
    | .Lib .Ref | .Lib .RefMut => some (free_regions (.mk c rs []))
    | .Tuple | .Array _ | .Slice | .Param _ | .Lib .Cell | .Lib .UnsafeCell | .Lib .RefCell => all seen ts
    | .Fn f =>
      if rs.isEmpty then all seen (ts.drop (f.arity + 1)) else if f.drops then some (free_regions (.mk c rs [])) else none
    | .Adt p =>
      if has_drop_impl ge p then some (free_regions (.mk c rs ts))
      else if seen.contains p then none
      else all (p :: seen) (((adt_ctors ge p).flatMap fun (_, q) => (ctor_fields ge q rs ts).map (·.2)).filter
        (!·.con matches .Fn _))

mutual

def rty_size : RTy → Nat
  | .mk _ _ ts => rty_sizes ts + 1

def rty_sizes : List RTy → Nat
  | [] => 0
  | t :: ts => rty_size t + rty_sizes ts

end

def dropped_regions (ge : Genv) (t : RTy) : DropUse :=
  drop_use ge (rty_size t + 8 * ge.adt_table.length + 8) [] t

def needs_drop (ge : Genv) (t : RTy) : Bool := (dropped_regions ge t).isSome

end RustLight.BorrowCheck
