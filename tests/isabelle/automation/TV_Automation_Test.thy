theory TV_Automation_Test
imports "RustLight_TV_Automation.TV_Sibling_Calls" "RustLight_TV_Automation.TV_Cases" "RustLight_TV_Automation.TV_Preserve" "RustLight_TV_Automation.TV_Box_Result" "RustLight_TV_Automation.TV_Derive_Link" "RustLight_TV_Automation.TV_Fixed" TV_Forward_Test
  TV_Resource_Entry_Test TV_Reuse_Test TV_Heap_Exit_Test "RustLight_TV_Automation.TV_Moved_Let"
  "RustLight_TV_Automation.TV_Match_Dispatch" "RustLight_TV_Automation.TV_Inline" "RustLight_TV_Automation.TV_Shape_Witness" "RustLight_TV_Automation.TV_Shape_Domain" "RustLight_TV_Automation.TV_Borrow_Wrapper"
begin

section \<open>Product domains and shared pure values\<close>

ML \<open>
local
  val ctxt = @{context}
  val check = TV_Task.prove_cover [] ctxt
  val pair = @{prop "source_covered (value_scope (\<lambda>vs. \<exists>v w.
      vs=[v,w] \<and> bool_value v \<and> bool_value w))
    (pure_values (\<lambda>vs. \<exists>v w. vs=[v,w] \<and> bool_value v \<and> bool_value w)
      (\<lambda>p. [VBool (fst p),VBool (snd p)]) VBool)"}
  val borrowed = @{prop "target_covered (shared_scope (product_value bool_value bool_value))
    (shared_values (product_value bool_value bool_value) (product_encode VBool VBool) VBool)"}
  val incomplete = @{prop "target_covered (shared_scope bool_value)
    (shared_values bool_value (\<lambda>_::bool. VBool False) VBool)"}
in
  val _ = TV_Certificate.symbolic (map check [pair,borrowed] @
    @{thms shared_source shared_target shared_entry quiet_shared clone_shared_var})
  val _ = if can check incomplete then error "accepted a partial encoding" else ()
end
\<close>

section \<open>Nested dispatch and retired temporaries\<close>

lemmas dispatch_nested = dispatch_hit_from[where d="Suc (Suc (Suc (Suc 0)))", unfolded add_Suc add_0]

lemma after_call_temp:
  "stack_slots t = stack_slots s @ replicate k StackDead \<Longrightarrow>
   stack_slots (end_let False (length (stack_slots s)) 1
     (t\<lparr>stack_slots := stack_slots t @ [StackMoved, StackValue v]\<rparr>)) =
   stack_slots s @ replicate (k+1) StackDead @ [StackValue v]"
  by (subst end_moved_temp, assumption) (simp only: replicate_add, simp)

lemma nested_constructor:
  assumes facts: "function_context ge p = None" "map_of (const_table ge) p = None"
    "map_of (ctor_table ge) p = Some (adt,FUnit)"
  shows "tv_expr_at ge fr
    (Expr (EBoxNew a (Expr (EBoxNew b
      (Expr (EPath (PathRef raw (Some p)) []) (Some t))) (Some u))) (Some v)) s
    (\<lambda>x z. x = VBox (Suc (length (heap_cells s))) \<and>
       heap_cells z = heap_cells s @
       [BoxValue (VCtor adt (last p) []), BoxValue (VBox (length (heap_cells s)))] \<and>
       stack_slots z = stack_slots s)"
  by (tv_construct facts, simp)

lemma tuple_with_instance:
  assumes facts: "function_context ge p = None" "map_of (const_table ge) p = None"
    "map_of (ctor_table ge) p = Some (adt,FUnit)"
  shows "tv_expr_at ge fr (Expr (ETuple [Expr (EPath (PathRef raw (Some p)) [t]) (Some a),
             Expr (ELit (LBool b)) (Some TyBool)]) (Some (TyTuple [a,TyBool]))) s
          (\<lambda>v u. v = VTuple [VCtor adt (last p) [],VBool b] \<and> u=s)"
  by (tv_construct facts, simp)

lemma pair_constructor_order:
  assumes facts: "function_context ge p = None" "prepare_call ge p [] = None"
    "map_of (const_table ge) p = None"
    "map_of (ctor_table ge) p = Some (adt,FTuple [f,g])"
  shows "tv_expr_at ge fr
    (Expr (ECall (Expr (EPath (PathRef raw (Some p)) []) (Some ft)) []
       [Expr (EBoxNew a (Expr (ELit (LBool x)) (Some TyBool))) (Some (TyBox TyBool)),
        Expr (EBoxNew b (Expr (ELit (LBool y)) (Some TyBool))) (Some (TyBox TyBool))]) (Some ty)) s
    (\<lambda>v t. v = VCtor adt (last p)
          [VBox (length (heap_cells s)),VBox (Suc (length (heap_cells s)))] \<and>
       heap_cells t = heap_cells s @ [BoxValue (VBool x),BoxValue (VBool y)] \<and>
       stack_slots t = stack_slots s @ [StackValue (VFunction p)])"
  by (tv_construct facts, simp)

lemma three_field_constructor:
  assumes facts: "function_context ge p = None" "prepare_call ge p [] = None"
    "map_of (const_table ge) p = None"
    "map_of (ctor_table ge) p = Some (adt,FTuple [f,g,h])"
  shows "tv_expr_at ge fr
    (Expr (ECall (Expr (EPath (PathRef raw (Some p)) []) (Some ft)) []
       [Expr (ELit (LBool x)) (Some TyBool),Expr (ELit (LBool y)) (Some TyBool),
        Expr (ELit (LBool z)) (Some TyBool)]) (Some ty)) s
    (\<lambda>v t. v = VCtor adt (last p) [VBool x,VBool y,VBool z] \<and> t=callee_memory s p)"
  by (tv_construct facts, simp)

lemma ctor_wrong_size:
  assumes "map_of (ctor_table ge) p = Some (adt,FTuple fs)" "length xs \<noteq> length fs"
  shows "run (make_ctor ge p xs) s = (ResStuck,s)"
  by (simp add: assms emit_def)

lemma checked_trait_empty:
  assumes link: "tv_trait_body ge tr t name ts = Some (m,theta,ps,r,b)"
    and run: "reaches (\<lambda>k. finish_call (run_body k (eval_fuel k)
      (ge\<lparr>block_functions:=[]\<rparr>) m theta ps b [])) s Q"
  shows "tv_expr_at ge fr (Expr (ETraitCall tr t name ts []) (Some ty)) s Q"
  by (tv_trait link, rule tv_list_nil, rule run)

ML \<open>
TV_Certificate.symbolic @{thms ctor_path_args pair_constructor_order three_field_constructor ctor_wrong_size};
TV_Certificate.symbolic @{thms project_execution realizeE realize_bit realize_box realize_fields realize_ctor realize_pairE realize_stack ref_source ref_target};
TV_Certificate.symbolic @{thms heap_append_shape clone_operand suffix_clear clear_start clear_live product_scope box_join one_field field_front rebuild_fields pair_value pair_law heap_step region_apart region_before region_after region_fresh region_members};
TV_Certificate.symbolic @{thms instance_fields guard_clean guard_memory allocated_args fresh_last fresh_push fresh_build bare_bit bare_ctor bare_cons bare_nil};
TV_Certificate.symbolic @{thms bool_routes check_bit predicate_deref};
TV_Certificate.symbolic @{thms guard_after guard_split guard_read guard_equality bit_fresh same_bit_clone same_nil_clone same_fields_clone same_ctor_clone same_clone};
TV_Certificate.symbolic @{thms tuple_release tuple_exclusive fresh_product fresh_productE tv_let_pattern bind_pattern_hit retire_carrier};
TV_Certificate.symbolic @{thms transfer_prefix transfer_from_effect transfer_fresh transfer_temporary collapse_cleanup fresh_temp};
TV_Certificate.symbolic @{thms release_handle release_live suffix_exit cleanup_heap exit_owned exit_shared};
TV_Certificate.symbolic @{thms operand_resources operand_borrow operand_values operand_temporary};
TV_Certificate.symbolic @{thms size_induct_entry move_deref_let recur_clone recur_shared keep_suffix prefix_keep};
TV_Certificate.symbolic @{thms retire_suffix release_field read_heap_suffix read_both_suffix cell_after peano_layout.via_suffix peano_layout.next_outside};
TV_Certificate.symbolic @{thms tuple_with_instance nested_constructor construct_unit construct_item construct_prepared construct_trait construct_tail};
TV_Certificate.symbolic @{thms peano_layout.rep_exclusive checked_trait_empty tv_trait_call};
TV_Certificate.symbolic @{thms dispatch_read_append dispatch_nested dispatch_miss_from tv_let_moved_bind tv_item_call_args tv_let_moved_result after_call_temp}
\<close>

section \<open>Preservation across successive heap extensions\<close>

context
 fixes P :: "rval obs"
 assumes law: "exclusive_shape P"
begin

lemma two_appends:
 assumes r: "P s F v" and steps: "appended s (t::memory)" "appended t u"
 shows "P u F v"
 by (tv_carry appended_frame[OF law] : r steps)

lemma clone_then_box:
 assumes a: "appended s t" and f: "G \<subseteq> fresh_heap s"
   and e: "box_effect t G u" and r: "fresh_result P t u v"
 shows "fresh_result (unique_box P) s (u\<lparr>heap_cells := heap_cells u @ [BoxValue v]\<rparr>)
        (VBox (length (heap_cells u)))"
 by (tv_carry box_result_clone box_result_alloc(2)[OF law] : a f e r)

lemma old_after_child:
 assumes r: "P s F v" and e: "box_effect s {} u"
 shows "P u F v"
 by (tv_carry box_effect_keep[OF law] : r e)

lemma visit:
 assumes r: "P s F v"
 obtains z where "\<And>k::nat. 0 \<le> k \<Longrightarrow> P s F z"
 by (rule that[of v], rule r)

lemma visit_after_append:
 assumes r: "P s F v" and steps: "appended s (t::memory)" "appended t u"
 shows "\<exists>w. P u F w"
proof -
 obtain z where kept: "\<And>k::nat. 0 \<le> k \<Longrightarrow> P u F z"
   by (tv_follow visit that : appended_frame[OF law] : r steps)
 show ?thesis by (rule exI[of _ z], rule kept[of 0], simp)
qed

end

context
 fixes P :: "rval obs" and s t u :: memory and F :: footprint and v :: rval
 assumes law: "exclusive_shape P" and old: "P s F v" and edge: "appended s t"
begin
ML \<open>
val _ =
 let
   val ctxt = @{context}
   val goal = Goal.init (Thm.cterm_of ctxt @{prop "P u F v"})
   val used = Thm.assume (Thm.cterm_of ctxt @{prop "box_effect s F u"})
   val solve = TV_Preserve.tactic NONE @{thms box_effect_keep[OF law]} (used :: @{thms old}) ctxt
 in
   if is_some (Seq.pull (solve 1 goal)) then error "Reused a possibly retired footprint"
   else ()
 end
val _ =
 let
   val ctxt = @{context}
   val goal = Goal.init (Thm.cterm_of ctxt @{prop "P u F v"})
   val solve = TV_Preserve.tactic NONE @{thms appended_frame[OF law]} @{thms old edge} ctxt
 in
   if is_some (Seq.pull (solve 1 goal)) then error "Transport across missing heap extension"
   else ()
 end
\<close>
end


datatype flag_pair = PairOfBits bool bool
datatype 'a trail = Tip | Extend 'a "'a trail" | Join "'a trail" "'a trail"

rust_import example = "../../fixtures/automation"
definition example_env where "example_env = build_genv example"
local_setup \<open>TV_Derive_Link.setup "example_env" "sample"
  [("flag_rep",@{typ flag_pair}), ("trail_rep",@{typ "flag_pair trail"})]\<close>

lemma duplicate_labels:
  "\<not> enum_layout g p t [n,n] args"
  by (simp add: enum_layout_def)
lemma inconsistent_field:
  assumes "ctor_for g (p @ [tag]) t = Some (FTuple fs,[TyBool],t)"
  shows "\<not> enum_layout g p t [tag] [[TyBox TyBool]]"
  using assms by (simp add: enum_layout_def)

fun tally where
 "tally Tip = (0::nat)"
| "tally (Extend x t) = Suc (tally t)"
| "tally (Join l r) = tally l + tally r"
fun twice where
 "twice Tip = (0::nat)"
| "twice (Extend x t) = 2 + twice t"
| "twice (Join l r) = twice l + twice r"
definition inv where "inv t \<longleftrightarrow> twice t = 2 * tally t"
lemma inv_tip: "inv Tip" by (simp add: inv_def)
lemma inv_extend: "inv t \<Longrightarrow> inv (Extend x t)" by (simp add: inv_def)
lemma inv_join: "inv t \<Longrightarrow> inv u \<Longrightarrow> inv (Join t u)" by (simp add: inv_def distrib_left)
lemma by_cases: "inv t"
  by (tv_induct nat.induct trail.induct : inv_tip inv_extend inv_join : tally.simps)
lemma reports_one:
  fixes t :: "'a trail"
  assumes missing: "\<And>(l :: 'a trail) r. inv l \<Longrightarrow> inv r \<Longrightarrow> inv (Join l r)"
  shows "inv t"
  apply (tv_induct_gaps nat.induct trail.induct : inv_tip inv_extend : tally.simps)
  by (rule missing, assumption+)

context
 fixes ge :: genv and p m :: path_id and a b :: sym_id
 assumes prep: "prepare_call ge p [] = Some (ge,m,[],
    [(PVar Shared (Local a (AstIndex 0)),TyBool),
     (PVar Shared (Local b (AstIndex 1)),TyBool)],flag_body a b)"
begin
text \<open>An unrelated preparation must fail as a tactic, leaving the
  original goal available to the next method. A malformed preparation
  used to raise THM even before the entry rule had matched.\<close>
lemma fallback_on_mismatch:
 "validates_entry ge p (scalar_calls flag_args) (\<lambda>(a,b). flag_source a b) (scalar_spec flag_args)"
 apply (fixed_fwd TrueI flag_source_def)?
 apply (fixed_wp TrueI flag_source_def)?
 by (fixed_fwd prep flag_source_def)

lemma fixed_forward:
 "validates_entry ge p (scalar_calls flag_args) (\<lambda>(a,b). flag_source a b) (scalar_spec flag_args)"
 by (fixed_fwd prep flag_source_def)
lemma fixed_backward:
 "validates_entry ge p (scalar_calls flag_args) (\<lambda>(a,b). flag_source a b) (scalar_spec flag_args)"
 by (fixed_wp prep flag_source_def)
end

ML \<open>
TV_Certificate.symbolic @{thms flag_rep_exclusive trail_rep_exclusive by_cases two_appends visit_after_append
  clone_then_box old_after_child box_result_exit
  duplicate_labels inconsistent_field fallback_on_mismatch fixed_forward fixed_backward resource_box_test resource_entry_iff resource_var
  dispatch_test dispatch_hit dispatch_miss borrow_item_path borrow_pass bw_fixed bw_fresh}
\<close>
end
