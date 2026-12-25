import RustLight.Proofs.Growth

/-!
# No program brings storage back

Every part of the evaluator only goes forward (`all_grow`), by induction on the
fuel. So an address is never used again for something else, and a pointer to
storage that has ended is found out at its next use, whatever has been evaluated
in between (`dangling_forever`).

The proof follows the text of the evaluator (`grows`): a new operation needs a
lemma of its own, a new form of expression needs nothing.
-/

namespace RustLight

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact read_place_grows _ | exact end_guard_grows _ _ | exact retire_slot_grows _)

/-! ## By type -/

theorem reinterpret_grows (ge : Genv) (t : Ty) (v : Val) : (reinterpret ge t v).Grows := by
  fun_induction reinterpret ge t v <;> grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact reinterpret_grows _ _ _)

theorem there_grows (p : Pointer) : (there p).Grows := by unfold there; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact there_grows _)

theorem retag_with_grows (ge : Genv) (slot : Option Nat) : ∀ k t v, (retag_with ge slot k t v).Grows
  | 0, _, _ => by unfold retag_with; grows
  | k + 1, t, v => by
    have ih := retag_with_grows ge slot k
    unfold retag_with
    grows <;> exact ih _ _

theorem retag_grows (ge : Genv) (slot : Option Nat) (t : Ty) (v : Val) : (retag ge slot t v).Grows :=
  retag_with_grows ge slot _ t v

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact retag_grows _ _ _ _)

theorem transfer_grows (ge : Genv) (t : Ty) (p : Pointer) : (transfer ge t p).Grows := by unfold transfer; grows
theorem make_ref_grows (ge : Genv) (m : Mut) (t : Ty) (p : Pointer) : (make_ref ge m t p).Grows := by unfold make_ref; grows
theorem deref_place_grows (p : Pointer) : (deref_place p).Grows := by unfold deref_place; grows
theorem index_value_grows (v : Val) : (index_value v).Grows := by unfold index_value; grows
theorem array_at_grows (p : Pointer) : (array_at p).Grows := by unfold array_at; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact transfer_grows _ _ _ | exact make_ref_grows _ _ _ _ | exact deref_place_grows _ | exact index_value_grows _
  | exact array_at_grows _)

theorem follow_until_grows (stop : Ty → Bool) (t : Ty) (p : Pointer) : (follow_until stop t p).Grows := by
  fun_induction follow_until stop t p <;> grows <;> exact ‹∀ _, _› _

theorem checked_index_place_grows (p : Pointer) (i : Val) : (checked_index_place p i).Grows := by
  unfold checked_index_place; grows

theorem range_place_grows (p : Pointer) (k : RangeK) (lo hi : Option Val) : (range_place p k lo hi).Grows := by
  unfold range_place; grows

theorem all_plans_grows : ∀ as, (∀ a ∈ as, a.Grows) → (all_plans as).Grows
  | [], _ => pure_grows _
  | a :: as, h => by
    have := h a (by simp); have := all_plans_grows as fun b hb => h b (by simp [hb])
    simp only [all_plans]; grows

theorem first_plan_grows {α : Type} {f : α → Act (Option BindingPlan)} (h : ∀ x, (f x).Grows) : ∀ xs, (first_plan f xs).Grows
  | [] => pure_grows _
  | x :: xs => by have := first_plan_grows h xs; simp only [first_plan]; have := h x; grows

theorem match_pattern_grows (ge : Genv) : ∀ k mode pat t p, (match_pattern ge k mode pat t p).Grows
  | 0, _, _, _, _ => emit_grows _
  | k + 1, mode, pat, t, p => by
    have ih := match_pattern_grows ge k
    simp only [match_pattern]
    grows
    all_goals first
      | with_reducible exact ih _ _ _ _
      | (refine all_plans_grows _ fun a ha => ?_; simp only [List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; grows <;> exact ih _ _ _ _)
      | exact first_plan_grows (fun _ => ih _ _ _ _) _

theorem guard_env_grows (ge : Genv) : ∀ plan, (guard_env ge plan).Grows
  | [] => pure_grows _
  | (x, t, p, mode) :: plan => by have := guard_env_grows ge plan; simp only [guard_env]; grows

theorem commit_bindings_grows (ge : Genv) : ∀ plan, (commit_bindings ge plan).Grows
  | [] => pure_grows _
  | (x, t, p, mode) :: plan => by have := commit_bindings_grows ge plan; simp only [commit_bindings]; grows

theorem bind_value_grows (ge : Genv) (pat : Pat) (t : Ty) (p : Pointer) : (bind_value ge pat t p).Grows := by
  unfold bind_value; grows
  · exact match_pattern_grows _ _ _ _ _ _
  · exact commit_bindings_grows _ _

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact follow_until_grows _ _ _ | exact checked_index_place_grows _ _ | exact range_place_grows _ _ _ _
  | exact match_pattern_grows _ _ _ _ _ _ | exact guard_env_grows _ _ | exact commit_bindings_grows _ _
  | exact bind_value_grows _ _ _ _)

theorem follow_all_grows (t : Ty) (p : Pointer) : (follow_all t p).Grows := follow_until_grows _ _ _

/-! ## The library -/

theorem array_around_grows (p : Pointer) : (array_around p).Grows := by
  refine ⟨fun m => ?_⟩
  simp only [array_around]
  split <;> first | exact .refl _ | (split <;> exact .refl _)

theorem target_grows (v : Val) : (target v).Grows := by unfold target; grows
theorem int_arg_grows (v : Val) : (int_arg v).Grows := by unfold int_arg; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact follow_all_grows _ _ | exact array_around_grows _ | exact target_grows _ | exact int_arg_grows _)

theorem offset_pointer_grows (i : Bool) (v : Val) (k : Int) : (offset_pointer i v k).Grows := by unfold offset_pointer; grows
theorem slice_at_grows (v : Val) (n : Nat) : (slice_at v n).Grows := by unfold slice_at; grows
theorem slice_of_grows (v : Val) : (slice_of v).Grows := by unfold slice_of; grows
theorem read_raw_grows (p : Pointer) : (read_raw p).Grows := by unfold read_raw; grows
theorem vec_at_grows (p : Pointer) : (vec_at p).Grows := by unfold vec_at; grows
theorem new_vec_grows (n : Nat) : (new_vec n).Grows := by unfold new_vec; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact offset_pointer_grows _ _ _ | exact slice_at_grows _ _ | exact slice_of_grows _ | exact read_raw_grows _
  | exact vec_at_grows _ | exact new_vec_grows _)

theorem first_element_grows (v : Val) : (first_element v).Grows := by unfold first_element; grows
theorem sub_slice_grows (ge : Genv) (m : Mut) (t : Ty) (v : Val) (i n : Nat) : (sub_slice ge m t v i n).Grows := by
  unfold sub_slice; grows
theorem copy_elements_grows (src dst : Val) (n : Nat) (o : Bool) : (copy_elements src dst n o).Grows := by
  unfold copy_elements; grows
theorem vec_reserve_grows (t : Ty) (p : Pointer) (n : Nat) : (vec_reserve t p n).Grows := by unfold vec_reserve; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact first_element_grows _ | exact sub_slice_grows _ _ _ _ _ _ | exact copy_elements_grows _ _ _ _
  | exact vec_reserve_grows _ _ _)

/-- The hook for the implementations of `Clone` that a program has. -/
abbrev Cloner.Grows (user : AdtId → Option (Pointer → Act Val)) : Prop := ∀ c run, user c = some run → ∀ p, (run p).Grows

theorem done_grows : done.Grows := pure_grows _

theorem weak_grows (h : Nat) : (modify_mem fun m => { m with rc_weak := h :: m.rc_weak }).Grows :=
  modify_same fun m a => by cases a <;> rfl

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first | exact done_grows | exact weak_grows _)

section
variable (ge : Genv) {d : Dropper} (hd : d.Grows) {user : AdtId → Option (Pointer → Act Val)} (hu : Cloner.Grows user)
variable (f : Builtin) (ts : List Ty) (t : Ty) (vs : List Val) {other : Act Val} (ho : other.Grows)

include hd ho in
theorem pointer_call_grows : (pointer_call ge d t f vs other).Grows := by
  unfold pointer_call; split <;> grows
  all_goals exact drop_place_grows hd _

include hd ho in
theorem slice_call_grows : (slice_call ge d ts t f vs other).Grows := by
  unfold slice_call; split <;> grows
  all_goals exact discard_grows hd _

include hd ho in
theorem cell_call_grows : (cell_call ge d t f vs other).Grows := by
  unfold cell_call; split <;> grows
  all_goals first | exact discard_grows hd _ | exact drop_place_grows hd _

include ho in
theorem owner_call_grows : (owner_call ge t f vs other).Grows := by
  unfold owner_call; split <;> grows

include hu ho in
theorem vec_call_grows : (vec_call d user t f vs other).Grows := by
  unfold vec_call; split <;> grows
  all_goals exact clone_at_grows hu _ _ _

include hd hu in
theorem eval_builtin_grows : (eval_builtin ge d user f ts vs).Grows :=
  pointer_call_grows ge hd _ _ _ <| slice_call_grows ge hd _ _ _ _ <| cell_call_grows ge hd _ _ _ <|
    owner_call_grows ge _ _ _ <| vec_call_grows hu _ _ _ (stuck_grows _)

end

/-! ## Outcomes, closures and calls -/

theorem catch_return_grows {a : Act Val} (h : a.Grows) : (catch_return a).Grows := by
  refine ⟨fun m => ?_⟩
  have := h.later m
  simp only [catch_return]
  cases ha : a m with | mk o m₁ => rw [ha] at this; cases o <;> exact this

theorem catch_break_grows (l : SymId) {a : Act Val} (h : a.Grows) : (catch_break l a).Grows := by
  refine ⟨fun m => ?_⟩
  have := h.later m
  simp only [catch_break]
  cases ha : a m with | mk o m₁ =>
    rw [ha] at this
    cases o
    case ResBreak l' v => cases l' <;> simp only <;> first | exact this | (split <;> exact this)
    all_goals exact this

theorem catch_panic_grows {a : Act Unit} (h : a.Grows) : (catch_panic a).Grows := by
  refine ⟨fun m => ?_⟩
  have := h.later m
  simp only [catch_panic]
  cases ha : a m with | mk o m₁ => rw [ha] at this; cases o <;> exact this

theorem iterate_grows (l : Option SymId) (first : Tag) {a : Act Unit} (h : a.Grows) :
    ∀ n limit, (iterate l first a n limit).Grows
  | 0, _ => emit_grows _
  | n + 1, limit => by
    refine ⟨fun m => ?_⟩
    have swept : m.Later (m.sweep first limit).1 := by
      unfold Mem.sweep; dsimp only; split
      · exact .refl m
      · exact .of_eq fun a => by cases a <;> rfl
    have := swept.trans (h.later (m.sweep first limit).1)
    have next := fun limit => (iterate_grows l first h n limit).later
    simp only [iterate]
    cases ha : a (m.sweep first limit).1 with | mk o m₁ =>
      rw [ha] at this
      cases o <;> simp only
      case ResVal => exact this.trans (next _ _)
      case ResContinue => split <;> first | exact this.trans (next _ _) | exact this
      case ResBreak => split <;> exact this
      all_goals exact this

theorem expect_bool_grows (v : Val) : (expect_bool v).Grows := by unfold expect_bool; grows
theorem temporary_grows (cx : Ctx) (ext : Bool) (v : Val) : (temporary cx ext v).Grows := by unfold temporary; grows
theorem type_of_grows (e : Expr) : (type_of e).Grows := require_grows _ _
theorem construct_grows (p : PathId) (t : Ty) (vs : List Val) : (construct p t vs).Grows := by unfold construct; grows
theorem construct_applied_grows (ge : Genv) (p : PathId) (ts : List Ty) (vs : List Val) :
    (construct_applied ge p ts vs).Grows := by unfold construct_applied; grows
theorem ordered_fields_grows (ge : Genv) (p : PathId) (fs : List (SymId × Val)) : (ordered_fields ge p fs).Grows := by
  unfold ordered_fields; grows
theorem make_closure_grows (cx : Ctx) (mv : Bool) (args : List (Pat × Option Ty)) (rt : Option Ty) (b : Expr) :
    (make_closure cx mv args rt b).Grows := by unfold make_closure; grows
theorem capture_env_grows (c : ClosureCode) (caps : List (SymId × Val)) (p : Pointer) : (capture_env c caps p).Grows := by
  unfold capture_env; grows
theorem address_of_grows (t : Ty) (p : Pointer) : (address_of t p).Grows := by unfold address_of; grows
theorem cast_value_grows (ge : Genv) (u t : Ty) (v : Val) : (cast_value ge u t v).Grows := by unfold cast_value; grows
theorem callee_place_grows : ∀ k p, (callee_place k p).Grows
  | 0, _ => emit_grows _
  | k + 1, p => by
    have ih := callee_place_grows k
    unfold callee_place
    grows

theorem callee_at_grows (k : Nat) (ge : Genv) (t : Ty) (p : Pointer) : (callee_at k ge t p).Grows := by
  have := callee_place_grows k
  unfold callee_at; grows; exact this _
theorem alloc_argument_grows (ge : Genv) (t : Ty) (v : Val) : (alloc_argument ge t v).Grows := by unfold alloc_argument; grows

theorem bind_args_grows (ge : Genv) : ∀ ps vs, (bind_args ge ps vs).Grows
  | [], [] => pure_grows _
  | (p, t) :: ps, v :: vs => by
    have := bind_args_grows ge ps vs; have := alloc_argument_grows ge t v
    simp only [bind_args]; grows
  | [], _ :: _ => stuck_grows _
  | _ :: _, [] => stuck_grows _

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact expect_bool_grows _ | exact temporary_grows _ _ _ | exact type_of_grows _ | exact construct_grows _ _ _ | exact construct_applied_grows _ _ _ _
  | exact ordered_fields_grows _ _ _ | exact make_closure_grows _ _ _ _ _ | exact capture_env_grows _ _ _
  | exact address_of_grows _ _ | exact cast_value_grows _ _ _ _ | exact callee_at_grows _ _ _ _
  | exact alloc_argument_grows _ _ _ | exact bind_args_grows _ _ _
  | apply catch_return_grows | apply catch_break_grows | apply catch_panic_grows | apply iterate_grows)

/-! ## The evaluator -/

/-- All parts of the evaluator with the fuel `k` only go forward. -/
structure AllGrow (k : Nat) : Prop where
  drops : ∀ prog, (dropper k prog).Grows
  clones : ∀ prog, Cloner.Grows (cloner k prog)
  expr : ∀ cx ext e, (eval_expr k cx ext e).Grows
  place : ∀ cx ext e, (eval_place k cx ext e).Grows
  static : ∀ prog p, (static_place k prog p).Grows
  exprs : ∀ cx ext es, (eval_exprs k cx ext es).Grows
  loop : ∀ cx l b, (eval_loop k cx l b).Grows
  while_ : ∀ cx l c b, (eval_while k cx l c b).Grows
  else_ : ∀ cx ext alt, (eval_else k cx ext alt).Grows
  chain : ∀ cx ext cs b, (eval_chain k cx ext cs b).Grows
  arms : ∀ cx ext p t cases, (eval_arms k cx ext p t cases).Grows
  block : ∀ cx ext b, (eval_block k cx ext b).Grows
  stmts : ∀ cx ext ss tail, (eval_stmts k cx ext ss tail).Grows
  call : ∀ cx ext f es, (eval_call k cx ext f es).Grows
  function : ∀ prog key vs, (call_function k prog key vs).Grows
  callee : ∀ prog c vs, (call_callee k prog c vs).Grows

theorem static_grows (p : PathId) (n : Nat) : (modify_mem fun mem => { mem with statics := (p, n) :: mem.statics }).Grows :=
  modify_same fun m a => by cases a <;> rfl

/-- `grows` with what is known for less fuel. -/
macro "grows_with" ih:ident : tactic => `(tactic| (
  grows
  all_goals repeat' with_reducible first
    | exact ($ih).expr _ _ _ | exact ($ih).place _ _ _ | exact ($ih).static _ _ | exact ($ih).exprs _ _ _
    | exact ($ih).loop _ _ _ | exact ($ih).while_ _ _ _ _ | exact ($ih).else_ _ _ _ | exact ($ih).chain _ _ _ _
    | exact ($ih).arms _ _ _ _ _ | exact ($ih).block _ _ _ | exact ($ih).stmts _ _ _ _ | exact ($ih).call _ _ _ _
    | exact ($ih).function _ _ _ | exact ($ih).callee _ _ _ | exact static_grows _ _
    | apply local_scope_grows (($ih).drops _) | apply let_scope_grows (($ih).drops _)
    | apply holding_grows (($ih).drops _) | exact discard_grows (($ih).drops _) _
    | exact assign_place_grows (($ih).drops _) _ _ | exact clone_at_grows (($ih).clones _) _ _ _
    | exact eval_builtin_grows _ (($ih).drops _) (($ih).clones _) _ _ _
    | grows_step))

theorem all_grow : ∀ k, AllGrow k
  | 0 => by
    constructor
    case drops => intro prog c run h p; simp [dropper] at h; obtain ⟨_, _, rfl⟩ := h; exact emit_grows _
    case clones => intro prog c run h p; simp [cloner] at h; obtain ⟨_, _, rfl⟩ := h; exact emit_grows _
    all_goals intros; exact emit_grows _
  | k + 1 => by
    have ih := all_grow k
    constructor
    case drops =>
      intro prog c run h p; simp [dropper] at h; obtain ⟨_, _, rfl⟩ := h
      exact bind_grows (ih.function _ _ _) fun _ => pure_grows _
    case clones => intro prog c run h p; simp [cloner] at h; obtain ⟨_, _, rfl⟩ := h; exact ih.function _ _ _
    case expr => intros; simp only [eval_expr]; grows_with ih
    case place => intros; simp only [eval_place]; grows_with ih
    case static => intros; simp only [static_place]; grows_with ih
    case exprs => intros; simp only [eval_exprs]; grows_with ih
    case loop => intros; simp only [eval_loop]; grows_with ih
    case while_ => intros; simp only [eval_while]; grows_with ih
    case else_ => intros; simp only [eval_else]; grows_with ih
    case chain => intros; simp only [eval_chain]; grows_with ih
    case arms => intros; simp only [eval_arms]; grows_with ih
    case block => intros; simp only [eval_block]; grows_with ih
    case stmts => intros; simp only [eval_stmts]; grows_with ih
    case call => intros; simp only [eval_call]; grows_with ih
    case function => intros; simp only [call_function]; grows_with ih
    case callee => intros; simp only [call_callee]; grows_with ih

/-- Evaluation never brings storage back and never loses an address. -/
theorem eval_expr_later (k : Nat) (cx : Ctx) (ext : Bool) (e : Expr) (m : Mem) : m.Later (eval_expr k cx ext e m).2 :=
  ((all_grow k).expr cx ext e).later m

/-- The same for a call, `Drop` implementations included. -/
theorem call_function_later (k : Nat) (prog : Program) (key : FnKey) (vs : List Val) (m : Mem) :
    m.Later (call_function k prog key vs m).2 :=
  ((all_grow k).function prog key vs).later m

/-- Once a pointer is dangling, every later use of it is stuck as such: after any
evaluation, a read, a write or a move through it finds it out. -/
theorem dangling_forever {m : Mem} {p : Pointer} (h : m.entry p.root = some .Dead) (k : Nat) (cx : Ctx) (ext : Bool)
    (e : Expr) (v : Val) :
    let m' := (eval_expr k cx ext e m).2
    read_place p m' = (.ResStuck .Dangling, m') ∧ write_place p v m' = (.ResStuck .Dangling, m') ∧
      move_place p m' = (.ResStuck .Dangling, m') :=
  (dead_access ((eval_expr_later k cx ext e m).dead _ h) v).2

end RustLight
