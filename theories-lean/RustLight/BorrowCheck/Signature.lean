import RustLight.BorrowCheck.Types

/-!
# Signatures with regions

The lifetimes of a function come from its declaration, since elaboration drops
them: those written, those left out (elision), and what the bounds say.
-/

namespace RustLight.BorrowCheck

/-- A signature. The first regions it binds are the ones with a name. -/
structure Sig where
  names : List SymId := []
  count : Nat := 0
  outlives : List Outlives := []
  args : List RTy := []
  ret : RTy
  deriving Repr, Inhabited

mutual

/-- The names of the lifetimes written in a type. -/
def written_lifetimes : Ty → List SymId
  | .TyRef l _ t => (match l with
    | some (.LtNamed s) => [s]
    | _ => []) ++ written_lifetimes t
  | .TyTuple ts | .TyAdt _ ts => written_lifetimes_list ts
  | .TyDynFn ts t | .TyFn _ ts t => written_lifetimes_list ts ++ written_lifetimes t
  | .TyBox t | .TyRc t | .TyPhantom t | .TySlice t | .TyArray t _ | .TyArrayOf t _ | .TyContainer _ _ t
  | .TyPtr _ t | .TyLib _ t => written_lifetimes t
  | .TyLifetime (.LtNamed s) => [s]
  | _ => []

def written_lifetimes_list : List Ty → List SymId
  | [] => []
  | t :: ts => written_lifetimes t ++ written_lifetimes_list ts

end

mutual

/-- The lifetimes that count for elision: not those in the type of a callable. -/
def elision_regions : RTy → List Region
  | .mk (.Fn _) _ _ => []
  | .mk _ rs ts => (rs.filter fun
      | .Bound _ => true
      | r => r == static) ++ elision_regions_list ts

def elision_regions_list : List RTy → List Region
  | [] => []
  | t :: ts => elision_regions t ++ elision_regions_list ts

end

/-- The parameter is `self`. -/
def is_receiver (ge : Genv) : Pat → Bool
  | .PRawIdent n | .PVar _ (.Raw n) => symbol_name ge.symbols n == "self"
  | _ => false

/-- What the bounds of a function say about regions. -/
def bound_outlives (env : TyEnv) (gs : List Gparam) (ws : List Wpred) : List Outlives :=
  let region := fun (l : Lt) => match l with
    | .LtStatic => some static
    | .LtAnon => none
    | .LtNamed s => env.lifetimes.lookup s
  let type_bounds := fun (t : RTy) (bs : List Bound) => bs.flatMap fun
    | .BLifetime l => (region l).toList.flatMap fun r => (all_regions t).map (·, r)
    | .BTrait _ _ | .BMaybeSized => []
  let read := fun t => read_ty (m := Id) static static (read_fuel env.ge t) env static t
  gs.flatMap (fun
    | .GPType n bs => ((env.types.lookup n).map (type_bounds · bs)).getD []
    | .GPLifetime _ | .GPConst _ => []) ++
  ws.flatMap fun
    | .WType t bs => type_bounds (read t) bs
    | .WLifetime l ls => (region l).toList.flatMap fun r => (ls.filterMap region).map (r, ·)

/-- The signature of a function that is declared where `env` says; `none` if a
lifetime has to be written, and is not. `head` is the type of the implementation
it belongs to, as written in its module. -/
def read_sig (env : TyEnv) (head : Option (PathId × Ty)) (sig : FnSig) : Option Sig := do
  let ge := env.ge
  let written := head.toList.map (·.2) ++ sig.args.map (·.2) ++ sig.ret.toList
  let names := (written.flatMap written_lifetimes).eraseDups
  let env := { env with lifetimes := names.zipIdx.map fun (s, i) => (s, .Bound i) }
  let read := fun env t => read_ty (m := StateM Nat) (modifyGet fun n => (.Bound n, n + 1)) (pure static)
    (read_fuel ge t) env (pure static) t
  let ((env, args), count) := (do
    let self ← head.mapM fun (m, t) => read { env with module := m } t
    let env := { env with self := self.orElse fun _ => env.self }
    return (env, ← sig.args.mapM fun (_, t) => read env t) : StateM Nat _).run names.length
  let receiver := match sig.args, args with
    | (p, _) :: _, .mk (.Ref _) [r] _ :: _ => if is_receiver ge p then some r else none
    | _, _ => none
  let elided := receiver.orElse fun _ => match (elision_regions_list args).eraseDups with
    | [r] => some r
    | _ => none
  let raw := sig.ret.getD .TyUnit
  let ret ← read_ty (m := Option) elided (some static) (read_fuel ge raw) env (some static) raw
  return { names, count, outlives := bound_outlives env sig.gparams sig.preds, args, ret }

/-- What the bounds of a function say of its parameters that are callables: the number of
the parameter, and `dyn Fn(A) -> B` with the regions that the names have in `env`. -/
def callable_bounds (env : TyEnv) (sig : FnSig) : List (Nat × RTy) :=
  let bounds := sig.gparams.flatMap (fun
    | .GPType n bs => bs.map ([n], ·)
    | _ => []) ++ sig.preds.flatMap fun
    | .WType (.TyAdt p []) bs => bs.map (p.written_path, ·)
    | _ => []
  sig.args.zipIdx.flatMap fun ((_, t), i) => match t with
    | .TyAdt p [] => bounds.filterMap fun (q, b) => match callable_bound env.ge b with
      | some (name, u) => if q == p.written_path then
          let u := match u with
            | .TyDynFn ts r => dyn_callable (trait_mode name) ts r
            | u => u
          some (i, read_ty (m := Id) static static (read_fuel env.ge u) env static u) else none
      | none => none
    | _ => []

/-- The signature with these regions for those it binds. -/
def Sig.at (s : Sig) (regions : List Region) : Sig :=
  let replace := fun r => match r with
    | .Bound i => regions.getD i r
    | _ => r
  { s with
    count := 0, outlives := s.outlives.map fun (a, b) => (replace a, replace b)
    args := map_bound_list (m := Id) replace s.args, ret := map_bound (m := Id) replace s.ret }

/-- The signature with a new region for each of those it binds. -/
def Sig.instantiate {m : Type → Type} [Monad m] (fresh : m Region) (s : Sig) : m Sig := do
  return s.at (← (List.replicate s.count ()).mapM fun _ => fresh)

/-- The type of a function as a value. -/
def Sig.callable (s : Sig) : RTy :=
  .mk (.Fn { arity := s.args.length, outlives := s.outlives }) [] (s.ret :: s.args)

/-- The signature of a callable. -/
def callable_sig (f : Callable) (parts : List RTy) : Sig :=
  let count := (all_regions_list parts ++ f.outlives.flatMap fun (a, b) => [a, b]).foldl (fun n r => match r with
    | .Bound i => max n (i + 1)
    | _ => n) 0
  { count, outlives := f.outlives, args := (parts.drop 1).take f.arity, ret := parts.headD (plain .TyUnit) }

/-- What holds because the type exists: what a reference leads to outlives it. The
fuel bounds the depth of the type, also through the fields of structs. -/
def implied_outlives (ge : Genv) : Nat → RTy → List Outlives
  | 0, _ => []
  | k + 1, .mk c rs ts =>
    let here := match c, rs with
      | .Ref _, [r] | .Lib _, [r] => (all_regions_list ts).map (·, r)
      | .Adt p, _ =>
        if rs.isEmpty then [] else (adt_ctors ge p).flatMap fun (_, q) =>
          (ctor_fields ge q rs ts).flatMap fun (_, t) => implied_outlives ge k t
      | _, _ => []
    here ++ ts.flatMap (implied_outlives ge k)

/-- A field of the type has a reference without a lifetime. -/
def lacks_lifetime (ge : Genv) (p : PathId) : Bool :=
  let env : TyEnv := { ge, module := p.dropLast }
  (adt_ctors ge p).any fun (_, q) => match ge.ctor_table.lookup q with
    | none => false
    | some (_, fs) => (field_types fs).any fun t =>
      (read_ty (m := Option) none (some static) (read_fuel ge t)
        { env with lifetimes := (written_lifetimes t).map (·, static) } (some static) t).isNone

end RustLight.BorrowCheck
