import RustLight.Elab.Constants
import RustLight.Surface.Mono

/-!
# Name resolution

`theories/elab/RL_Resolve.thy`. Every variable gets a number of its own, every
path the item it means, and a bare name in a pattern is told apart as a
variable or a constructor.

A pass here is a state monad that fails with a message; in Isabelle it fails
with `None`. A message begins with the error code of rustc, where it has one.

Lean only, and only for a function that is elaborated for its type arguments
(`Genv.late_types`): the names of the standard library, `Self`, paths through a
type (`S::<i32>::new`, `T::f`), statics, and the forms that are replaced by others:
`for`, `let else`.
-/

namespace RustLight

/-- The result of a pass: a value, or the reason why there is none. -/
abbrev Elab := Except String

/-- The state is the next free number of a variable. -/
abbrev Fresh := StateT Nat Elab

def lift_f {α} (x : Option α) (why : String) : Fresh α := match x with
  | some v => pure v
  | none => throw why

def require_f (ok : Bool) (why : String) : Fresh Unit := if ok then pure () else throw why

def opt_f {α β} (f : α → Fresh β) : Option α → Fresh (Option β)
  | none => pure none
  | some x => some <$> f x

def fresh_local : Fresh Nat := modifyGet fun n => (n, n + 1)

/-- The variables in scope, innermost first. -/
abbrev Scope := List (SymId × Nat)

def distinct {α} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

def value_paths (ge : Genv) : PathTable Unit :=
  (ge.fn_table.map (·.1) ++ ge.ctor_table.filterMap (fun (p, _, fs) => match fs with
    | .FNamed _ => none
    | _ => some p) ++ ge.const_table.map (·.1) ++ ge.static_table.map (·.1)).map (·, ())

/-- The path of the type `Self`, if it is a struct or an enum. -/
def self_owner (ge : Genv) (m : PathId) : Option PathId :=
  match ge.self_type with
  | some (.TyAdt ⟨_, some p⟩ _) => some p
  | some t => impl_owner ge m t
  | none => none

def self_arguments (ge : Genv) : List Ty :=
  match ge.self_type with
  | some (.TyAdt _ ts) => ts
  | _ => []

def begins_with_self (ge : Genv) (p : PathId) : Bool :=
  p.head?.any fun n => symbol_name ge.symbols n == "Self"

def find_item {α} (ge : Genv) (table : PathTable α) (m p : PathId) : Option PathId :=
  if !ge.late_types then lookup_path ge table m p
  else if begins_with_self ge p then do
    let q := (← self_owner ge m) ++ p.drop 1
    if has_key table q then some q else none
  else lookup_item ge table m p

/-- The constructor before `{`, which may be written with an alias of its type. -/
def find_struct (ge : Genv) (m p : PathId) : Option PathId :=
  (find_item ge ge.ctor_table m p).orElse fun _ => do
    if !ge.late_types then none
    let q ← adt_owner (ge.alias_table.length + 1) ge m p
    if has_key ge.ctor_table q then some q else none

def resolve_ref {α} (ge : Genv) (tbl : PathTable α) (m : PathId) (p : PathRef) (code : String := "E0425") :
    Fresh PathRef :=
  lift_f ((find_item ge tbl m p.written_path).map fun q => ⟨p.written_path, some q⟩)
    s!"{code}: cannot find `{show_path ge p.written_path}`"

def local_symbol : Name → Option SymId
  | .Raw s | .Local s _ => some s
  | _ => none

def resolve_ident (ge : Genv) (m : PathId) (env : Scope) (x : Name) : Fresh Name :=
  let get := fun s => match env.lookup s with
    | some y => some (Name.Local s y)
    | none => ((local_fn_path ge s).orElse fun _ => find_item ge (value_paths ge) m [s]).map (Name.Global s)
  match x with
  | .Raw s | .Local s _ | .Global s _ =>
    lift_f (get s) s!"E0425: cannot find value `{symbol_name ge.symbols s}` in this scope"
  | .Gen _ => throw "a generated name in the source"

/-! ## Patterns -/

def bare_pattern_ctor (ge : Genv) (m : PathId) (s : SymId) : Option PathId := do
  let p ← find_item ge (value_paths ge) m [s]
  match ← ge.ctor_table.lookup p with
  | (_, .FNamed _) => none
  | _ => some p

mutual

def mark_pattern (ge : Genv) (m : PathId) : Pat → Pat
  | .PRawIdent s => match bare_pattern_ctor ge m s with
    | none => .PVar .Shared (.Raw s)
    | some p => .PCtor ⟨[s], some p⟩ none
  | .PAt k x p => .PAt k x (mark_pattern ge m p)
  | .PRef k p => .PRef k (mark_pattern ge m p)
  | .PTuple ps => .PTuple (mark_patterns ge m ps)
  | .PCtor p none => .PCtor p none
  | .PCtor p (some ps) => .PCtor p (some (mark_patterns ge m ps))
  | .PStruct p fs rest => .PStruct p (mark_field_patterns ge m fs) rest
  | .POr ps => .POr (mark_patterns ge m ps)
  | .PSlice before rest after => .PSlice (mark_patterns ge m before) rest (mark_patterns ge m after)
  | p => p

def mark_patterns (ge : Genv) (m : PathId) : List Pat → List Pat
  | [] => []
  | p :: ps => mark_pattern ge m p :: mark_patterns ge m ps

def mark_field_patterns (ge : Genv) (m : PathId) : List (SymId × Pat) → List (SymId × Pat)
  | [] => []
  | (n, p) :: fs => (n, mark_pattern ge m p) :: mark_field_patterns ge m fs

end

def bound_ident (env : Scope) (x : Name) : Fresh Name :=
  lift_f (do
    let s ← local_symbol x
    (env.lookup s).map (Name.Local s)) "a variable of a pattern without a number"

/-- A `const`, a static or a constructor cannot be shadowed by a variable. -/
def can_bind_name (ge : Genv) (m : PathId) (x : Name) : Bool :=
  match local_symbol x with
  | none => false
  | some n => match lookup_path_hits ge (value_paths ge) m [n] with
    | [] => true
    | [p] => !has_key ge.const_table p && !has_key ge.ctor_table p && !has_key ge.static_table p
    | _ => false

def ctor_pat_shape : Fields → Option (List Pat) → Bool
  | .FUnit, none => true
  | .FTuple ts, some ps => ts.length == ps.length
  | _, _ => false

def same_set {α} [BEq α] (xs ys : List α) : Bool := xs.all ys.contains && ys.all xs.contains

def bind_pat : Nat → Genv → PathId → Scope → Pat → Fresh Pat
  | 0, _, _, _, _ => throw "fuel"
  | k + 1, ge, m, env, p =>
    let sub := bind_pat k ge m env
    let ctor := fun (path : PathRef) => do
      let target ← resolve_ref ge ge.ctor_table m path "E0531"
      let (_, shape) ← lift_f (target.resolved_path.bind (List.lookup · ge.ctor_table)) "not a constructor"
      return (target, shape)
    let name_ok := fun x => require_f (can_bind_name ge m x)
      "E0530: a variable cannot have the name of a constant, a static or a constructor"
    match p with
    | .PVar u x => do
      name_ok x
      return .PVar u (← bound_ident env x)
    | .PByRef u x => do
      name_ok x
      return .PByRef u (← bound_ident env x)
    | .PAt u x q => do
      name_ok x
      return .PAt u (← bound_ident env x) (← sub q)
    | .PRef u q => return .PRef u (← sub q)
    | .PTuple ps => return .PTuple (← ps.mapM sub)
    | .PCtor path ps => do
      let (target, shape) ← ctor path
      require_f (ctor_pat_shape shape ps) "E0023: the pattern does not fit the constructor"
      return .PCtor target (← opt_f (·.mapM sub) ps)
    | .PAssocUnit path _ n => do
      let (target, shape) ← ctor (source_path (path.written_path ++ [n]))
      require_f (shape == .FUnit) "the pattern does not fit the constructor"
      return .PCtor target none
    | .PStruct path fs rest => do
      let (target, shape) ← ctor path
      let union := target.resolved_path.any (is_union ge)
      if union then
        require_f (!rest) "`..` cannot be used in union patterns"
        require_f (fs.length == 1) "union patterns should have exactly one field"
      require_f (match shape with
        | .FNamed members => distinct (fs.map (·.1)) && (fs.map (·.1)).all ((members.map (·.2.1)).contains ·) &&
            (rest || union || members.length == fs.length)
        | _ => false) (match shape with
          | .FNamed members => if (fs.map (·.1)).all ((members.map (·.2.1)).contains ·)
              then "E0027: the pattern does not mention all fields" else "E0026: the struct has no such field"
          | _ => "E0769: the pattern does not fit the struct")
      return .PStruct target (← fs.mapM fun (n, q) => return (n, ← sub q)) rest
    | .POr ps => do
      let qs ← ps.mapM sub
      require_f (match qs.map pat_bindings with
        | [] => false
        | bs :: bss => distinct bs && bss.all fun xs => distinct xs && same_set xs bs)
        "E0408: the alternatives of a pattern bind different variables"
      require_f (qs.all fun q => same_set (ref_bindings q) (ref_bindings (qs.headD .PWild)))
        "E0409: a variable is bound in different ways in the alternatives of a pattern"
      return .POr qs
    | .PSlice before rest after => do
      if let some (some x, _) := rest then name_ok x
      let rest ← opt_f (fun (x, u) => return (← opt_f (bound_ident env) x, u)) rest
      return .PSlice (← before.mapM sub) rest (← after.mapM sub)
    | _ => return p

def resolve_pattern (ge : Genv) (m : PathId) (p : Pat) : Fresh Pat := do
  let q := mark_pattern ge m p
  let names := ((pat_bindings q).filterMap local_symbol).eraseDups
  let ids ← names.mapM fun _ => fresh_local
  let bound ← bind_pat (pat_size q + 1) ge m (names.zip ids) q
  require_f (distinct (pat_bindings bound)) "E0416: a variable is bound twice in a pattern"
  return bound

def bindings (p : Pat) : Scope :=
  (pat_bindings p).filterMap fun x => match x with
    | .Local s uid => some (s, uid)
    | _ => none

/-! ## Types -/

def resolve_type : Nat → Genv → PathId → Ty → Fresh Ty
  | 0, _, _, _ => throw "fuel"
  | k + 1, ge, m, t =>
    let sub := resolve_type k ge m
    match t with
    | .TyAdt p [] => return .TyAdt (← resolve_ref ge (type_namespace ge) m p) []
    | .TyTuple ts => return .TyTuple (← ts.mapM sub)
    | .TyBox a => return .TyBox (← sub a)
    | .TyRc a => return .TyRc (← sub a)
    | .TyContainer p k a =>
      if k == .CPhantom || !standard_container ge m p k then throw "the container is not that of std"
      else return .TyContainer p k (← sub a)
    | .TyRef l u a => return .TyRef l u (← sub a)
    | _ => if wf_mono_ty t then return t else throw "the type is not in the monomorphic fragment"

def resolved_ty (ge : Genv) (m : PathId) (t : Ty) : Fresh Ty :=
  if ge.late_types then return t else resolve_type (ty_size t + 1) ge m t

/-! ## Calls

Lean only. The path of a call may name a function of the library, a method of a
trait, or a function of a type that is only known when types are. -/

/-- A call of a function of the library. -/
def library_call (g : LibFn) (p : PathId) (ts : List Ty) (es : List Expr) : Fresh EKind := do
  require_f (es.length == g.args.length) s!"E0061: `{"::".intercalate g.path}` takes {g.args.length} arguments"
  -- `Box::<T>::new(e)`
  let typed := fun e => if ts.isEmpty then e else Expr.mk (.EIdentity p ts e) none
  match g.call, es with
  | .Call f, _ => return .EBuiltin f ts es
  | .NewBox, [e] => return .EBoxNew none (typed e)
  | .NewRc, [e] => return .ERcNew none (typed e)
  | .Same, [e] => return .EIdentity p ts e
  | .Clone, [e] => return .EMethod e SYM_CLONE [] [] none
  | .Operator op, [a, b] =>
    let pointer := fun e => Expr.mk (.ECast e (.TyPtr .Shared (ts.headD .TyInfer))) none
    return .EBinOp op (pointer a) (pointer b)
  | _, _ => throw s!"`{"::".intercalate g.path}` is not supported as a function"

/-- The function of the library that the path means, unless the crate has an item
of that name. -/
def library_function_at (ge : Genv) (m p : PathId) : Option LibFn :=
  if begins_with_self ge p then none else (std_item ge m p).bind library_function

/-- A call of `p::<ts>`. A path through a type that is not found is left to the
inference of types, as `EAssocPath`. -/
def path_call (ge : Genv) (m p : PathId) (ts : List Ty) (es : List Expr) : Fresh EKind :=
  match find_item ge (value_paths ge) m p with
  | some q =>
    if begins_with_self ge p && !has_key ge.ctor_table q then
      return .ECall (.mk (.EAssocPath (source_path p.dropLast) [] (last_name p)) none) ts es
    else
      let ts := if begins_with_self ge p then self_arguments ge else ts
      return .ECall (.mk (match p, ts with
        | [n], [] => .EVar (.Global n q)
        | _, _ => .EPath ⟨p, some q⟩ ts) none) [] es
  | none => match library_function_at ge m p with
    | some g => library_call g p ts es
    | none => do
      if p.length < 2 then throw s!"E0425: cannot find function `{show_path ge p}` in this scope"
      match find_item ge ge.trait_table m p.dropLast with
      | some tr => return .ETraitCall tr .TyInfer (last_name p) ts es
      | none => return .ECall (.mk (.EAssocPath (source_path p.dropLast) [] (last_name p)) none) ts es

/-- A call of `p::<ts>::n`. -/
def assoc_call (ge : Genv) (m : PathId) (p : PathId) (ts : List Ty) (n : SymId) (es : List Expr) : Fresh EKind :=
  let path := p ++ [n]
  match if p.isEmpty then none else find_item ge ge.ctor_table m path with
  | some q => return .ECall (.mk (.EPath ⟨path, some q⟩ ts) none) [] es
  | none => match if p.isEmpty then none else library_function_at ge m path with
    | some g => library_call g path ts es
    | none => return .ECall (.mk (.EAssocPath (source_path p) ts n) none) [] es

/-- The value `PhantomData::<T>`, which is written `() as PhantomData<T>`. -/
def phantom_value (ge : Genv) (m p : PathId) (ts : List Ty) : Option EKind :=
  if ge.late_types && (find_item ge (value_paths ge) m p).isNone &&
      (std_item ge m p == some (container_names .CPhantom) || standard_container ge m p .CPhantom)
  then some (.ECast (.mk (.ELit .LUnit) none) (.TyPhantom (ts.headD .TyInfer))) else none

/-! ## Forms that are replaced

Lean only. -/

def bare (k : EKind) : Expr := .mk k none

/-- A name for a variable that is not in the source. -/
def hidden_name (ge : Genv) : Fresh Name := do
  return .Local ((symbol ge.symbols "").getD 0) (← fresh_local)

mutual

/-- The pattern for the left side of an assignment, with a new variable for each place
in it. -/
def assigned_pattern (ge : Genv) : Expr → Fresh (Pat × List (Expr × Name))
  | .mk (.ETuple es) _ => do
    let (ps, places) ← assigned_patterns ge es
    return (.PTuple ps, places)
  | .mk (.EArray es) _ => do
    let (ps, places) ← assigned_patterns ge es
    return (.PSlice ps none [], places)
  | e => do
    let x ← hidden_name ge
    return (.PVar .Shared x, [(e, x)])

def assigned_patterns (ge : Genv) : List Expr → Fresh (List Pat × List (Expr × Name))
  | [] => return ([], [])
  | e :: es => do
    let (p, xs) ← assigned_pattern ge e
    let (ps, ys) ← assigned_patterns ge es
    return (p :: ps, xs ++ ys)

end

/-- `(a, b) = e` is `{ let (x, y) = e; a = x; b = y; }`. -/
def assign_parts (ge : Genv) (l r : Expr) : Fresh EKind := do
  let (p, places) ← assigned_pattern ge l
  return .EBlock (.mk (.SLet p none (some r) :: places.map fun (e, x) => .SExpr (bare (.EAssign e (bare (.EVar x)))) true) none)

/-- A place that can be named twice. -/
def plain_place : Expr → Bool
  | .mk (.EVar _) _ => true
  | .mk (.EField e _) _ | .mk (.EUnOp .OpDeref e) _ => plain_place e
  | _ => false

/-- `S { a: x, ..e }`, which `CheckInstance.struct_update` makes when types are known. The
last field is the tuple of `e` and, if `e` is not a place, of variables for the values of
`e` and of the other fields. -/
def struct_base (ge : Genv) (fields : Nat) (e : Expr) : Fresh Expr := do
  require_f ge.late_types "`..` is not in the monomorphic fragment"
  let xs ← if plain_place e then pure [] else (List.replicate (fields + 1) ()).mapM fun _ => hidden_name ge
  return bare (.ETuple (e :: xs.map fun x => bare (.EVar x)))

/-- `for p in lo..hi { body }`:

    { let mut i = lo; let end = hi; loop { if i < end { let p = i; i += 1; body } else { break; } } }

and with `..=` a variable `more` tells whether there is another round. -/
def for_range (ge : Genv) (label : Option SymId) (p : Pat) (lo hi : Expr) (k : RangeK) (body : Blk) : Fresh EKind := do
  let i ← hidden_name ge
  let last ← hidden_name ge
  let more ← hidden_name ge
  let var := fun x => bare (.EVar x)
  let next := bare (.EAssignOp .OpAdd (var i) (bare (.ELit (.LInt 1 none))))
  let bool := fun b => bare (.ELit (.LBool b))
  let start := [Stmt.SLet (.PVar .Mut i) none (some lo), .SLet (.PVar .Shared last) none (some hi)]
  let (start, test, step) := match k with
    | .HalfOpen => (start, bare (.EBinOp .OpLt (var i) (var last)), Stmt.SExpr next true)
    | .Closed => (start ++ [.SLet (.PVar .Mut more) none (some (bare (.EBinOp .OpLe (var i) (var last))))], var more,
        .SExpr (bare (.EIf (bare (.EBinOp .OpLt (var i) (var last))) (.mk [.SExpr next true] none)
          (some (bare (.EBlock (.mk [.SExpr (bare (.EAssign (var more) (bool false))) true] none)))))) false)
  let round := Blk.mk [.SLet p none (some (var i)), step] (some (bare (.EBlock body)))
  let loop := bare (.ELoop (.mk [] (some (bare (.EIf test round (some (bare (.EBlock (.mk [.SBreak] none)))))))))
  return .EBlock (.mk start (some (match label with
    | none => loop
    | some l => bare (.ELabeled l loop))))

/-- `for p in e { body }`, as rustc has it:

    match e { x => match x.into_iter() { mut it =>
      loop { match it.next() { None => break, Some(p) => { body } } } } }

What `into_iter` is depends on the type of `e` (`Methods.into_iter_i`); the target `[]`
says that it is that of a `for`. -/
def for_each (ge : Genv) (label : Option SymId) (p : Pat) (e : Expr) (body : Blk) : Fresh EKind := do
  let x ← hidden_name ge
  let it ← hidden_name ge
  let name := fun s => lift_f (symbol ge.symbols s) s!"cannot find `{s}`"
  let ctor := fun s ps => (do
    let path ← lift_f (std_path ge ["option", "Option", s]) s!"cannot find `{s}`"
    return Pat.PCtor ⟨path, some path⟩ ps : Fresh Pat)
  let call := fun x n target => (do return bare (.EMethod (bare (.EVar x)) (← name n) [] [] target) : Fresh Expr)
  let one := fun e p body => bare (.EMatch e [.mk p none body])
  let loop := bare (.ELoop (.mk [] (some (bare (.EMatch (← call it "next" none)
    [.mk (← ctor "None" none) none (bare (.EBlock (.mk [.SBreak] none))),
     .mk (← ctor "Some" (some [p])) none (bare (.EBlock body))])))))
  let loop := match label with
    | none => loop
    | some l => bare (.ELabeled l loop)
  return (one e (.PVar .Shared x) (one (← call x "into_iter" (some [])) (.PVar .Mut it) loop)).kind

mutual

/-- Whether the pattern binds the variable as `mut x`. -/
def binds_mutably (x : Name) : Pat → Bool
  | .PVar m y => m == .Mut && x == y
  | .PAt m y p => (m == .Mut && x == y) || binds_mutably x p
  | .PRef _ p => binds_mutably x p
  | .PTuple ps | .PCtor _ (some ps) | .POr ps => some_binds_mutably x ps
  | .PStruct _ fs _ => field_binds_mutably x fs
  | .PSlice before rest after => some_binds_mutably x before || some_binds_mutably x after ||
      rest == some (some x, .Mut)
  | _ => false

def some_binds_mutably (x : Name) : List Pat → Bool
  | [] => false
  | p :: ps => binds_mutably x p || some_binds_mutably x ps

def field_binds_mutably (x : Name) : List (SymId × Pat) → Bool
  | [] => false
  | (_, p) :: fs => binds_mutably x p || field_binds_mutably x fs

end

def is_static (ge : Genv) (p : PathRef) : Bool := p.resolved_path.any (has_key ge.static_table)

/-- The expression stands for a place in memory, not for a value. -/
def place_expr (ge : Genv) (e : Expr) : Bool :=
  match e.kind with
  | .EVar (.Global _ _) => false
  | .EVar _ | .EField _ _ | .EIndex _ _ | .EUnOp .OpDeref _ => true
  | .EPath p _ => is_static ge p
  | _ => false

/-- `let p: t = e else { els };` with the variables `x, ..` of `p`:

    let (x, ..) = 'l: { match e { p => break 'l (x, ..), _ => {} } let _: ! = els; };

What `e` leaves behind is dropped before `els` runs. `inner` is `p` with other
variables, and `l` is no label of a program. With a type, `e` is `{ let y: t = e; y }`.

A value lives as long as the variables if `p` has a `ref`, or if `e` borrows the
result of a call:

    let y = e;
    let (x, ..) = 'l: { match y { p => break 'l (x, ..), _ => {} } { let _z = y; } let _: ! = els; }; -/
def let_else (ge : Genv) (p inner : Pat) (t : Option Ty) (e : Expr) (els : Blk) : Fresh (List Stmt) := do
  let y ← hidden_name ge
  let var := bare (.EVar y)
  let borrowed := fun m (a : Expr) u =>
    if a.kind matches .ECall _ _ _ | .EMethod _ _ _ _ _ then some (a, u, bare (.EBorrow m var)) else none
  let kept := match e.kind, t with
    | .EBorrow m a, none => borrowed m a none
    | .EBorrow m a, some (.TyRef _ _ u) => borrowed m a (some u)
    | _, _ => none
  let kept := if (ref_bindings p).isEmpty || place_expr ge e then kept else some (e, t, var)
  let z ← hidden_name ge
  let (before, e, after) ← match kept, t with
    | some (a, u, e), _ => do
      let drop := bare (.EBlock (.mk [.SLet (.PVar .Shared z) none (some var)] none))
      pure ([Stmt.SLet (.PVar .Mut y) u (some a)], e, [Stmt.SExpr drop true])
    | none, none => pure ([], e, [])
    | none, some t =>
      pure ([], bare (.EBlock (.mk [.SLet (.PVar .Shared y) (some t) (some e)] (some var))), [])
  let outer := (pat_bindings p).map fun x => Pat.PVar (if binds_mutably x p then .Mut else .Shared) x
  let values := (pat_bindings inner).map fun x => bare (.EVar x)
  let (x, v) := match outer, values with
    | [x], [v] => (x, v)
    | xs, vs => (if xs.isEmpty then .PWild else .PTuple xs, bare (.ETuple vs))
  let l := (symbol ge.symbols "").getD 0
  let test := bare (.EMatch e [.mk inner none (bare (.EBreak (some l) (some v))), .mk .PWild none (bare (.ETuple []))])
  return before ++ [.SLet x none (some (bare (.ELabeled l (bare (.EBlock
    (.mk (.SExpr test true :: after ++ [.SLet (.PVar .Shared z) (some .TyNever) (some (bare (.EBlock els)))]) none))))))]

/-! ## Expressions and blocks -/

/-- `enter_block` with the variables that the names of the block do not hide. -/
def enter_scope (ge : Genv) (m : PathId) (env : Scope) (b : Blk) : Fresh (Genv × PathId × Scope) := do
  let (ge, inner) := enter_block ge m b
  if inner == m then return (ge, m, env)
  let types := names_of_types ge inner
  let values := ((value_paths ge).map (·.1)).filter (·.dropLast == inner)
  require_f (distinct types && distinct values) "E0428: two items of a block have the same name"
  return (ge, inner, env.filter fun (s, _) => home ge inner [s] != inner)

def resolve_decl_with (visit : Genv → PathId → Scope → Blk → Fresh Blk) (ge : Genv) (m : PathId) (f : FnDecl) :
    Fresh FnDecl := do
  let sig := f.sig
  let args ← sig.args.mapM fun (p, t) => return (← resolve_pattern ge m p, ← resolved_ty ge m t)
  let scope := args.flatMap fun (p, _) => bindings p
  require_f (distinct (scope.map (·.1))) "E0415: two parameters have the same name"
  let out ← opt_f (resolved_ty ge m) sig.ret
  -- Without their values, which `check_instance` knows, the parameters are only names.
  let names := f.sig.gparams.filterMap fun g => match g with
    | .GPConst n => some (n, 0)
    | _ => none
  let ge := { ge with const_params := ge.const_params ++ names }
  let (ge, m, scope) ← enter_scope ge m scope f.body
  let body ← visit ge m scope f.body
  return .mk f.attrs f.vis { sig with args := args, ret := out } body

/-- The clauses of a let chain, each in the scope of those before it. -/
def resolve_conditions (visit : Scope → Expr → Fresh Expr) (ge : Genv) (m : PathId) :
    Scope → List (Option Pat × Expr) → Fresh (List (Option Pat × Expr) × Scope)
  | env, [] => return ([], env)
  | env, (p, c) :: cs => do
    let x ← visit env c
    let q ← opt_f (resolve_pattern ge m) p
    let (ys, env') ← resolve_conditions visit ge m ((q.map bindings).getD [] ++ env) cs
    return ((q, x) :: ys, env')

def std_new (ge : Genv) (m : PathId) (p : Option PathId) (k : ContainerKind) : Bool :=
  standard_new ge m p k || (ge.late_types && p.any fun p => std_item ge m p == some (container_names k ++ ["new"]))

/-- A `for` loop whose parts `visit` resolves. -/
def resolve_for (visit : Expr → Fresh Expr) (ge : Genv) (m : PathId) (label : Option SymId) (p : Pat) (e : Expr)
    (body : Pat → Fresh Blk) : Fresh EKind := do
  match e.kind with
  | .ERange (some lo) (some hi) k => do
    let lo ← visit lo
    let hi ← visit hi
    let q ← resolve_pattern ge m p
    for_range ge label q lo hi k (← body q)
  | _ => do
    require_f ge.late_types "`for` is not in the monomorphic fragment"
    let x ← visit e
    let q ← resolve_pattern ge m p
    for_each ge label q x (← body q)

mutual

def resolve_expr (fuel : Nat) (ge : Genv) (m : PathId) (env : Scope) (e : Expr) : Fresh Expr :=
  match fuel with
  | 0 => throw "fuel"
  | k + 1 => do
    let sub := fun e => resolve_expr k ge m env e
    let block := fun env b => do
      let (ge, m, env) ← enter_scope ge m env b
      resolve_block k ge m env b
    let typ := resolved_ty ge m
    let ctor := resolve_ref ge ge.ctor_table m
    let struct := fun (p : PathRef) => match find_struct ge m p.written_path with
      | some q => (return ⟨p.written_path, some q⟩ : Fresh PathRef)
      | none => throw s!"E0422: cannot find struct `{show_path ge p.written_path}`"
    let value := resolve_ref ge (value_paths ge) m
    let local_path := fun (p : PathRef) => match p.written_path with
      | [s] => local_fn_path ge s
      | _ => none
    let local_name := fun s => (env.lookup s).isSome || (local_fn_path ge s).isSome
    -- An element that is a constant need not be `Copy`.
    let repeated := fun (e : Expr) (n : Nat) => do
      let x ← sub e
      let constant : Bool := match e.kind, x.kind with
        | _, .EPath ⟨_, some q⟩ _ | _, .EVar (.Global _ q) =>
          (ge.const_table.lookup q).any fun (t, _) => !(t matches .TyInt _ | .TyBool | .TyChar)
        | _, _ => false
      return .ERepeat (if constant then .mk (.EConst (.mk [] (some x))) none else x) n
    let node : EKind ← match e.kind with
      | .ELit l => pure (.ELit l)
      | .EVar x =>
        let phantom := (local_symbol x).bind fun s =>
          if (env.lookup s).isSome || (local_fn_path ge s).isSome then none else phantom_value ge m [s] []
        let parameter := (local_symbol x).bind fun s => if local_name s then none else ge.const_params.lookup s
        match phantom, parameter with
        | some k, _ => pure k
        | none, some n => pure (.ELit (.LInt n (some .Usize)))
        | none, none => do pure (.EVar (← resolve_ident ge m env x))
      | .EPath p ts =>
        if !ge.late_types then do pure (.EPath (← value p) ts)
        else if let some k := phantom_value ge m p.written_path ts then pure k
        else if let some q := local_path p then pure (.EPath ⟨p.written_path, some q⟩ ts)
        else match ← path_call ge m p.written_path ts [] with
          | .ECall (.mk (.EAssocPath q us n) _) [] _ => pure (.EAssocPath q us n)
          | .ECall (.mk k _) [] _ => pure k
          | .ETraitCall tr t n ts _ => pure (.ETraitPath tr t n ts)
          | _ => throw s!"`{show_path ge p.written_path}` is not supported as a value"
      | .EAssocPath p ts n =>
        if !ge.late_types then do pure (.EPath (← value (source_path (p.written_path ++ [n]))) ts)
        else match ← assoc_call ge m p.written_path ts n [] with
          | .ECall (.mk k _) [] _ => pure k
          | _ => throw s!"`{show_path ge (p.written_path ++ [n])}` is not supported as a value"
      | .EArray es => do pure (.EArray (← es.mapM sub))
      | .EIndex a i => do pure (.EIndex (← sub a) (← sub i))
      | .ELoop b => do pure (.ELoop (← block env b))
      | .EWhile c b => do pure (.EWhile (← sub c) (← block env b))
      | .ETraitCall tr t n ts es => do
        let path ← lift_f (find_item ge ge.trait_table m tr) s!"E0405: cannot find trait `{show_path ge tr}`"
        pure (.ETraitCall path t n ts (← es.mapM sub))
      | .ETraitPath tr t n ts => do
        pure (.ETraitPath (← lift_f (find_item ge ge.trait_table m tr) s!"E0405: cannot find trait `{show_path ge tr}`") t n ts)
      | .EClosure mv args ret e => do
        let params ← args.mapM fun (p, t) => return (← resolve_pattern ge m p, t)
        let bs := params.flatMap fun (p, _) => bindings p
        require_f (distinct (bs.map (·.1))) "E0415: two parameters have the same name"
        pure (.EClosure mv params ret (← resolve_expr k ge m (bs ++ env) e))
      | .ECtor p ts es => do pure (.ECtor (← ctor p) ts (← es.mapM sub))
      | .EStruct p ts fs => do
        let ts := if ge.late_types && begins_with_self ge p.written_path then self_arguments ge else ts
        let q ← struct p
        let fs ← fs.mapM fun (n, e) => do
          let x ← sub e
          return (n, ← if n == BASE_FIELD then struct_base ge (fs.length - 1) x else pure x)
        pure (.EStruct q ts fs)
      | .ETuple es => do pure (.ETuple (← es.mapM sub))
      | .EField e f => do pure (.EField (← sub e) f)
      | .EUnOp op e => do pure (.EUnOp op (← sub e))
      | .EBinOp op l r => do pure (.EBinOp op (← sub l) (← sub r))
      | .ECast e t => do pure (.ECast (← sub e) (← typ t))
      | .EBorrow u e => do pure (.EBorrow u (← sub e))
      | .ECall f ts es => match f.kind with
        | .EVar (.Raw s) =>
          if !ge.late_types || local_name s then do pure (.ECall (← sub f) ts (← es.mapM sub))
          else do path_call ge m [s] [] (← es.mapM sub)
        | .EPath p us =>
          if !ge.late_types then do pure (.ECall (← sub f) ts (← es.mapM sub))
          else match local_path p with
            | some q => do pure (.ECall (.mk (.EPath ⟨p.written_path, some q⟩ us) none) [] (← es.mapM sub))
            | none => do path_call ge m p.written_path us (← es.mapM sub)
        | .EAssocPath p us n =>
          if !ge.late_types then do pure (.ECall (← sub f) ts (← es.mapM sub))
          else do assoc_call ge m p.written_path us n (← es.mapM sub)
        | _ => do pure (.ECall (← sub f) ts (← es.mapM sub))
      | .EMethod e n ts es _ => do pure (.EMethod (← sub e) n ts (← es.mapM sub) none)
      | .EIdentity p ts e => do
        require_f (standard_path ge m p ["std", "convert", "identity"] false ||
          (ge.late_types && std_item ge m p == some ["convert", "identity"])) "`identity` is not that of std"
        pure (.EIdentity p (← ts.mapM typ) (← sub e))
      | .EBoxNew p e => do
        require_f (std_new ge m p .CBox) "`Box` is not that of std"
        pure (.EBoxNew p (← sub e))
      | .ERcNew p e => do
        require_f (std_new ge m p .CRc) "`Rc` is not that of std"
        pure (.ERcNew p (← sub e))
      | .EPanic msg => do
        require_f (standard_panic_macro ge m) "`panic!` is not that of std"
        pure (.EPanic msg)
      | .EBlock b => do pure (.EBlock (← block env b))
      | .EIf e b alt => do pure (.EIf (← sub e) (← block env b) (← opt_f sub alt))
      | .EIfLetChain cs b alt => do
        let (qs, env') ← resolve_conditions (fun env e => resolve_expr k ge m env e) ge m env cs
        pure (.EIfLetChain qs (← block env' b) (← opt_f sub alt))
      | .EIfLet p e b alt => do
        let x ← sub e
        let q ← resolve_pattern ge m p
        pure (.EIfLet q x (← block (bindings q ++ env) b) (← opt_f sub alt))
      | .EMatch e arms => do
        let x ← sub e
        let ys ← arms.mapM fun arm => match arm with
          | .mk p guard body => do
            let q ← resolve_pattern ge m p
            let visit := fun e => resolve_expr k ge m (bindings q ++ env) e
            return Arm.mk q (← opt_f visit guard) (← visit body)
        pure (.EMatch x ys)
      | .EAssign l r => match ge.late_types, l.kind with
        | true, .ETuple _ | true, .EArray _ => do assign_parts ge (← sub l) (← sub r)
        | _, _ => do pure (.EAssign (← sub l) (← sub r))
      | .EAssignOp op l r => do pure (.EAssignOp op (← sub l) (← sub r))
      | .EAddrOf u e => do pure (.EAddrOf u (← sub e))
      | .EUnsafe b => do pure (.EUnsafe (← block env b))
      | .EConst b => do pure (.EConst (← block [] b))
      | .ERange lo hi kind => do pure (.ERange (← opt_f sub lo) (← opt_f sub hi) kind)
      | .ERepeat e n => repeated e n
      | .ERepeatOf e n => do
        match const_length ge m n with
        | .ok n => repeated e n
        | .error why => throw why
      | .EBuiltin f ts es => do pure (.EBuiltin f ts (← es.mapM sub))
      | .EBreak l e => do pure (.EBreak l (← opt_f sub e))
      | .EContinue l => pure (.EContinue l)
      | .EOffsetOf t fs => pure (.EOffsetOf t fs)
      | .EReturn e => do pure (.EReturn (← opt_f sub e))
      | .ETry e => do pure (.ETry (← sub e))
      | .ELabeled l e => match e.kind with
        | .EFor p e b => resolve_for sub ge m (some l) p e fun q => block (bindings q ++ env) b
        | _ => do pure (.ELabeled l (← sub e))
      | .EFor p e b => resolve_for sub ge m none p e fun q => block (bindings q ++ env) b
    -- The number of a closure stays.
    return .mk node (typeof_expr e)
termination_by structural fuel

def resolve_block (fuel : Nat) (ge : Genv) (m : PathId) (env : Scope) (b : Blk) : Fresh Blk :=
  match fuel with
  | 0 => throw "fuel"
  | k + 1 => do
    let sub := fun e => resolve_expr k ge m env e
    match b with
    | .mk [] tail => return .mk [] (← opt_f sub tail)
    | .mk (s :: ss) tail => do
      let (stmts, scope) ← match s with
        | .SLet p ann init => do
          let x ← opt_f sub init
          let q ← resolve_pattern ge m p
          let t ← opt_f (resolved_ty ge m) ann
          pure ([Stmt.SLet q t x], bindings q ++ env)
        | .SExpr e semi => do pure ([.SExpr (← sub e) semi], env)
        | .SReturn e => do pure ([.SReturn (← opt_f sub e)], env)
        | .SBreak => pure ([.SBreak], env)
        | .SContinue => pure ([.SContinue], env)
        | .SLocalFn f => do
          require_f (!((local_fns ge.symbols ss).map (·.1)).contains (function_name f)) "E0428: two functions have the same name"
          -- It is resolved when it is called.
          if ge.late_types then pure ([.SLocalFn f], env) else
          let g ← resolve_decl_with (fun ge m env b => resolve_block k ge m env b) ge m f
          pure ([.SLocalFn g], env)
        | .SLetElse p ann init els => do
          let x ← sub init
          let q ← resolve_pattern ge m p
          let inner ← resolve_pattern ge m p
          let (inside, module, outer) ← enter_scope ge m env els
          let els ← resolve_block k inside module outer els
          pure (← let_else ge q inner ann x els, bindings q ++ env)
        | .SLocalItem i => pure ([.SLocalItem i], env)
      let rest ← resolve_block k ge m scope (.mk ss tail)
      return .mk (stmts ++ rest.stmts) rest.tail
termination_by structural fuel

end

/-! ## Items of the monomorphic fragment -/

def resolve_function (ge : Genv) (m : PathId) (f : FnDecl) : Fresh FnDecl :=
  resolve_decl_with (resolve_block (body_fuel (blk_size f.body))) ge m f

def resolve_fields (ge : Genv) (m : PathId) : Fields → Fresh Fields
  | .FUnit => return .FUnit
  | .FTuple fs => return .FTuple (← fs.mapM fun (v, t) => return (v, ← resolved_ty ge m t))
  | .FNamed fs => return .FNamed (← fs.mapM fun (v, n, t) => return (v, n, ← resolved_ty ge m t))

def resolve_leaf (ge : Genv) (m : PathId) : Item → Fresh Item
  | .IFn f => return .IFn (← resolve_function ge m f)
  | .IConst v n t e => do
    let u ← resolved_ty ge m t
    return .IConst v n u (← resolve_expr (body_fuel (expr_size e)) ge m [] e)
  | .IEnum a v n g w vs => return .IEnum a v n g w (← vs.mapM fun (s, fs) => return (s, ← resolve_fields ge m fs))
  | .IStruct a v n g w fs => return .IStruct a v n g w (← resolve_fields ge m fs)
  | .IAlias v n g w t => return .IAlias v n g w (← resolved_ty ge m t)
  | .IUse v u => return .IUse v u
  | .IMod v n none => return .IMod v n none
  | .IImpl a [] none t [] fs => do
    let u ← resolved_ty ge m t
    return .IImpl a [] none u [] (← fs.mapM (resolve_function ge m))
  | _ => throw "the item is not in the monomorphic fragment"

mutual

def resolve_item (ge : Genv) (m : PathId) : Item → Fresh Item
  | .IMod v n (some xs) => return .IMod v n (some (← resolve_items ge (m ++ [n]) xs))
  | .IAttributed attrs x => return .IAttributed attrs (← resolve_item ge m x)
  | .IModuleLints lints xs => return .IModuleLints lints (← resolve_items ge m xs)
  | i => resolve_leaf ge m i

def resolve_items (ge : Genv) (m : PathId) : List Item → Fresh (List Item)
  | [] => return []
  | i :: is => return (← resolve_item ge m i) :: (← resolve_items ge m is)

end

def resolve_modules (ge : Genv) (c : Crate) : Elab Crate := do
  if !wf_mono c then throw "the crate is not in the monomorphic fragment"
  if !distinct ((value_paths ge).map (·.1)) || !distinct (ge.use_table.map (·.1)) then
    throw "two items have the same name"
  let (ms, _) ← (c.modules.mapM fun (md : Module) => do
    let items ← resolve_items ge md.path md.items
    return ({ md with items := items } : Module)).run 0
  return { c with modules := ms }

/-- The crate with all its names resolved. -/
def resolve_crate (ge : Genv) (c : Crate) : Elab Crate := do
  let c' ← resolve_modules ge c
  if same_surface c c' then return c' else throw "resolution has changed the source"

/-! ## What a function needs -/

def global_mentions : Expr → List PathId → List PathId
  | .mk (.EVar (.Global _ p)) _, ps => p :: ps
  | .mk (.EPath p _) _, ps => p.resolved_path.toList ++ ps
  | _, ps => ps

def references (e : Expr) (children : List (List PathId)) : List PathId := global_mentions e children.flatten

def resolved_edges : Item → List PathId
  | .IFn f => (fold_fn_decl references f).flatten
  | .IConst _ _ _ e => fold_expr references e
  | _ => []

/-- The functions, constants and constructors that `p` mentions. -/
def dependencies (ge : Genv) (p : PathId) : Elab (List PathId) :=
  let decl := match ge.fn_table.lookup p with
    | some f => some (Item.IFn f)
    | none => (ge.const_table.lookup p).map fun (t, e) => .IConst .Priv (last_name p) t e
  match decl with
  | some i => do
    if !wf_mono_item i then throw s!"`{show_path ge p}` is not in the monomorphic fragment"
    let (i, _) ← (resolve_item ge (fn_module ge p) i).run 0
    return (resolved_edges i).filter (!is_block_path ge ·)
  | none => if has_key ge.ctor_table p then return [] else throw s!"cannot find `{show_path ge p}`"

def reachable_paths : Nat → Genv → List PathId → List PathId → Elab (List PathId)
  | _, _, seen, [] => return seen
  | 0, _, _, _ :: _ => throw "fuel"
  | k + 1, ge, seen, p :: ps => do
    let ds ← dependencies ge p
    let more := ds.eraseDups.filter (!(p :: seen ++ ps).contains ·)
    reachable_paths k ge (p :: seen) (ps ++ more)

def keep_selected (ps : List PathId) (m : PathId) : Item → Bool
  | .IFn f => ps.contains (m ++ [function_name f])
  | .IConst _ n _ _ => ps.contains (m ++ [n])
  | i => wf_mono_item i

mutual

def select_item (ge : Genv) (ps : List PathId) (m : PathId) : Item → Option Item
  | .IMod v n (some xs) => some (.IMod v n (some (select_items ge ps (m ++ [n]) xs)))
  | .IAttributed attrs x => (select_item ge ps m x).map (.IAttributed attrs)
  | .IModuleLints lints xs => some (.IModuleLints lints (select_items ge ps m xs))
  | .IImpl a [] none (.TyAdt p []) [] fs => do
    let owner ← lookup_path ge ge.adt_table m p.written_path
    let gs := fs.filter fun f => ps.contains (owner ++ [function_name f])
    if gs.isEmpty then none else some (.IImpl a [] none (.TyAdt p []) [] gs)
  | i => if keep_selected ps m i then some i else none

def select_items (ge : Genv) (ps : List PathId) (m : PathId) : List Item → List Item
  | [] => []
  | i :: is => (select_item ge ps m i).toList ++ select_items ge ps m is

end

/-- The part of the crate that the functions `roots` need. -/
def select_entries (roots : List PathId) (c : Crate) : Elab Crate := do
  let ge := build_genv c
  let fuel := ge.fn_table.length + ge.const_table.length + ge.ctor_table.length
  if roots.isEmpty || !roots.all (has_key ge.fn_table) then throw "an entry is not a function"
  let ps ← reachable_paths fuel ge [] roots.eraseDups
  return { c with modules := c.modules.map fun m => { m with items := select_items ge ps m.path m.items } }

end RustLight
