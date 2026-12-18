theory TV_Generic_Test
  imports TV_Fn_Spec TV_List_Rep
begin

locale list_layout =
  fixes adt :: path_id and nil_id cons_id :: sym_id
  assumes diff: "nil_id \<noteq> cons_id"
begin

section \<open>Actual RustLight match arms, after specialization and resolution\<close>
abbreviation owner where "owner \<equiv> TyAdt (PathRef adt (Some adt)) []"
abbreviation qref where "qref i \<equiv> PathRef (adt @ [i]) (Some (adt @ [i]))"
abbreviation bit where "bit b \<equiv> Expr (ELit (LBool b)) (Some TyBool)"
definition empty_arms where
  "empty_arms rest = Arm (PCtor (qref nil_id) None) None (bit True) #
       Arm (PCtor (qref cons_id) (Some [PWild,PWild])) None (bit False) # rest"

definition empty_body where
  "empty_body name uid rest = Body [] (Some (Expr (EMatch
     (Expr (EVar (Local name uid)) (Some owner)) (empty_arms rest)) (Some TyBool)))"
definition empty_fn where
  "empty_fn f name uid rest = FnDecl [] Pub
     (FnSig f [] [(PVar Shared (Local name uid), owner)] (Some TyBool) [])
     (empty_body name uid rest)"

context
  fixes ge :: genv and et :: ty and fs :: "(vis \<times> ty) list"
  assumes n_sig: "ctor_sig ge (adt @ [nil_id]) = Some (FUnit, [], owner)"
      and c_sig: "ctor_sig ge (adt @ [cons_id]) = Some (FTuple fs, [et, TyBox owner], owner)"
begin
lemma nil_case:
  assumes peek: "execute (peek_place p) m = (ResVal (VCtor adt nil_id []),m)"
  shows "execute (eval_arms 4 ge fr p owner (empty_arms rest)) m = (ResVal (VBool True), m)"
  by (simp add: eval_arms_def numeral_eq_Suc eval_step_def eval_expr_step_def eval_arms_step_def scoped_def
    empty_arms_def bind_v_def pure_v_def emit_def n_sig c_sig peek positional_def
    commit_bindings_def literal_val_def Let_def)

lemma small_indices:
  "integer_of_nat (Suc 0) < 18446744073709551616"
  "integer_of_nat 0 < 18446744073709551616"
  by code_simp+

lemma cons_case:
  assumes peek: "execute (peek_place p) m = (ResVal (VCtor adt cons_id [v,w]),m)"
  shows "execute (eval_arms 4 ge fr p owner (empty_arms rest)) m = (ResVal (VBool False), m)"
  by (simp add: eval_arms_def numeral_eq_Suc eval_step_def eval_expr_step_def eval_arms_step_def scoped_def
    empty_arms_def bind_v_def pure_v_def emit_def n_sig c_sig peek positional_def diff
    commit_bindings_def literal_val_def Let_def checked_index_def small_indices neq_commute[of cons_id nil_id])
theorem is_empty_match:
  assumes rel: "list_shape adt nil_id cons_id R xs m F v"
      and peek: "execute (peek_place p) t = (ResVal v,t)"
  shows "execute (eval_arms 4 ge fr p owner (empty_arms rest)) t =
    (ResVal (VBool (xs = [])),t)"
proof (cases xs)
  case Nil
  with rel have v: "v = VCtor adt nil_id []" by auto
  show ?thesis using nil_case[OF peek[unfolded v]] by (simp add: Nil)
next
  case (Cons y ys)
  with rel obtain x w where v: "v = VCtor adt cons_id [x,w]" by auto
  show ?thesis using cons_case[OF peek[unfolded v]] by (simp add: Cons)
qed

abbreviation bound_mem where
  "bound_mem s v \<equiv> s\<lparr>stack_slots := stack_slots s @ [StackMoved,StackValue v]\<rparr>"
abbreviation param_pos where
  "param_pos s \<equiv> Place (StackSlot (Suc (length (stack_slots s)))) []"

lemma entry_peek:
  "execute (peek_place (param_pos s)) (bound_mem s v) = (ResVal v,bound_mem s v)"
  by (simp add: pure_v_def emit_def nth_append)

lemma parameter_move:
  assumes cp: "\<not> copy_ty ge owner" and iv: "intact v"
  shows "execute (do { q \<leftarrow> alloc_slot (StackValue v);
       bind_value 6 ge (PVar Shared (Local name uid)) owner q }) s =
     (ResVal [(uid,param_pos s)], bound_mem s v)"
  by (simp add: bind_value_def alloc_slot_def commit_bindings_def read_or_move_def cp
     move_place_def read_place_def bind_v_def pure_v_def emit_def numeral_eq_Suc
     iv nth_append list_update_append Let_def del: copy_ty.simps)

lemma tail_expr:
  assumes rel: "list_shape adt nil_id cons_id R xs s F v"
    and local: "map_of (variables fr) uid = Some (param_pos s)"
  shows "execute (eval_block_at (eval_fuel 6) ge fr (empty_body name uid rest)) (bound_mem s v)
     = (ResVal (VBool (xs = [])),bound_mem s v)"
proof -
  have obs: "execute (eval_arms_at (eval_fuel 4) ge fr (param_pos s) owner
     (empty_arms rest)) (bound_mem s v) = (ResVal (VBool (xs = [])),bound_mem s v)"
     using is_empty_match[OF rel entry_peek] by (simp add: eval_arms_def)
  have s4: "(4::nat) = Suc 3" by simp
  have s5: "(5::nat) = Suc 4" by simp
  have s6: "(6::nat) = Suc 5" by simp
  have step4: "eval_place_at (eval_fuel 4) = eval_place_step 3 (eval_fuel 3)"
    by (simp only: s4 eval_fuel.simps eval_step_def evaluator.select_convs)
  have place4: "eval_place_at (eval_fuel 4) ge fr (Expr (EVar (Local name uid)) (Some owner)) = pure_v (param_pos s)"
    by (simp add: step4 eval_place_step_def local)
  have step5: "eval_expr_at (eval_fuel 5) = eval_expr_step 4 (eval_fuel 4)"
    by (simp only: s5 eval_fuel.simps eval_step_def evaluator.select_convs)
  have step6: "eval_block_at (eval_fuel 6) = eval_block_step 5 (eval_fuel 5)"
    by (simp only: s6 eval_fuel.simps eval_step_def evaluator.select_convs)
  show ?thesis
    by (simp add: empty_body_def cleanup_unchanged step6 eval_block_step_def scoped_def step5 eval_expr_step_def
      place4 obs bind_v_def pure_v_def emit_def Let_def del: eval_fuel.simps)
qed

lemma call7: "eval_call 7 env p vs = finish_call (eval_call_step 6 (eval_fuel 6) env p [] vs)"
proof -
  have n: "(7::nat) = Suc 6" by simp
  show ?thesis by (simp only: n eval_call_def eval_fuel.simps eval_step_def evaluator.select_convs)
qed

theorem is_empty_call:
  assumes defn: "linked_context env path = Some (ge,md,empty_fn f name uid rest)"
      and ty: "decl_type ge md owner = Some owner"
      and cp: "\<not> copy_ty ge owner"
      and iv: "intact v" and rel: "list_shape adt nil_id cons_id R xs s F v"
  shows "execute (eval_call 7 env path [v]) s =
    (ResVal (VBool (xs = [])),(drop_value v s)\<lparr>stack_slots := stack_slots s @ [StackDead,StackDead]\<rparr>)"
proof -
  let ?fr = "\<lparr>variables = [(uid,param_pos s)], lexical_module = md, tenv = []\<rparr>"
  have local: "map_of (variables ?fr) uid = Some (param_pos s)" by simp
  note body = tail_expr[OF rel local, of name rest]
  have e: "enter_block ge md (empty_body name uid rest) = ge"
    by (simp add: empty_body_def)
  have param: "execute (bind_value 6 ge (PVar Shared (Local name uid)) owner
       (Place (StackSlot (length (stack_slots s))) []))
       (s\<lparr>stack_slots := stack_slots s @ [StackValue v]\<rparr>) = (ResVal [(uid,param_pos s)], bound_mem s v)"
    using parameter_move[OF cp iv, of name uid s] by (simp add: bind_v_def alloc_slot_def)
  have two: "replicate 2 StackDead = [StackDead,StackDead]" by (simp add: numeral_eq_Suc)
  show ?thesis
    by (simp add: call7 two finish_call_def cleanup_from_def retire_from_def eval_call_step_def prepare_call_def run_body_def bind_args_def defn empty_fn_def ty bind_v_def pure_v_def emit_def
          catch_return_def e Let_def param alloc_slot_def body
          del: eval_fuel.simps)
qed

end

definition empty_spec :: "'a value_rel \<Rightarrow> ('a list,bool) fn_spec" where
  "empty_spec R = \<lparr>fn_domain = (\<lambda>_. True),
     input_rel = (\<lambda>xs vs s. \<exists>F v. vs = [v] \<and> list_shape adt nil_id cons_id R xs s F v),
     output_rel = (\<lambda>b vs s w t. w = VBool b),
     effects = (\<lambda>xs vs s w t. length vs = 1 \<and>
       t = (drop_value (hd vs) s)\<lparr>stack_slots := stack_slots s @ [StackDead,StackDead]\<rparr>)\<rparr>"

context
  fixes ge :: genv and et :: ty and fs :: "(vis \<times> ty) list"
  assumes n_sig: "ctor_sig ge (adt @ [nil_id]) = Some (FUnit, [], owner)"
      and c_sig: "ctor_sig ge (adt @ [cons_id]) = Some (FTuple fs, [et, TyBox owner], owner)"
begin

theorem is_empty_tv:
  assumes defn: "linked_context env path = Some (ge,md,empty_fn f name uid rest)"
      and ty: "decl_type ge md owner = Some owner"
      and cp: "\<not> copy_ty ge owner"
      and elem: "wf_rel R"
  shows "fn_refinement env path (\<lambda>xs. xs = []) (empty_spec R)"
proof (rule fn_refinementI)
  fix xs vs s assume "fn_domain (empty_spec R) xs" "input_rel (empty_spec R) xs vs s"
  then obtain F v where vs: "vs = [v]" and rel: "list_shape adt nil_id cons_id R xs s F v"
    by (auto simp: empty_spec_def)
  have iv: "intact v" using list_shape_facts[OF elem rel] by blast
  show "tv_call_at env path vs s (fn_post (empty_spec R) xs (xs = []) vs s)"
    unfolding vs
    by (rule reaches_from_run, rule runs_monoI[where A="\<lambda>k. eval_call k env path [v]", OF is_empty_call[OF n_sig c_sig defn ty cp iv rel]])
       (auto intro: eval_call_mono simp: fn_post_def empty_spec_def)
qed

end
end

section \<open>Two manually instantiated target programs in the existing core\<close>

interpretation demo: list_layout "[0]" 1 2
  by unfold_locales code_simp

abbreviation demo_t where "demo_t \<equiv> TyAdt (PathRef [0] (Some [0])) []"
abbreviation demo_fields where "demo_fields et \<equiv> [(Priv,et), (Priv,TyBox demo_t)]"
definition demo_ge :: "ty \<Rightarrow> genv" where
  "demo_ge et = linked_genv (Crate (SymTab (map source_bytes
      [''MyList'', ''MyNil'', ''MyCons'', ''list_is_empty'', ''x0''])) [Module [] [
       IEnum [Derive [DClone]] Pub 0 [] [] [(1,FUnit),(2,FTuple (demo_fields et))],
       IFn (demo.empty_fn 3 4 0 [])]])"
lemma demo_function:
  "linked_context (demo_ge et) [3] = Some (demo_ge et,[],demo.empty_fn 3 4 0 [])"
  by (simp add: demo_ge_def linked_genv_def linked_context_def function_context_def demo.empty_fn_def Let_def)
lemma demo_nil: "ctor_sig (demo_ge et) [0,1] = Some (FUnit,[],demo_t)"
  by (simp add: demo_ge_def linked_genv_def ctor_sig_def Let_def)

lemma demo_move: "\<not> copy_ty (demo_ge et) demo_t"
  by (simp add: demo_ge_def linked_genv_def Let_def)
lemma demo_decl: "decl_type (demo_ge et) [] demo_t = Some demo_t"
  by (simp add: decl_type_def resolve_written_primitive_def demo_ge_def linked_genv_def Let_def)
lemma demo_cons:
  assumes prim: "decl_type (demo_ge et) [] et = Some et"
  shows "ctor_sig (demo_ge et) [0,2] = Some (FTuple (demo_fields et),[et,TyBox demo_t],demo_t)"
proof -
  have nd: "(2::ast_index) \<noteq> 1" by code_simp
  have tab: "map_of (ctor_table (demo_ge et)) [0,2] = Some ([0],FTuple (demo_fields et))"
    by (simp add: demo_ge_def linked_genv_def Let_def nd)
  have bt: "decl_type (demo_ge et) [] (TyBox demo_t) = Some (TyBox demo_t)"
    by (simp add: decl_type_def resolve_written_primitive_def demo_ge_def linked_genv_def Let_def)
  show ?thesis by (simp add: ctor_sig_def tab prim bt)
qed
lemma no_shadow:
  "symbol (SymTab [source_bytes ''MyList'',source_bytes ''MyNil'',source_bytes ''MyCons'',
      source_bytes ''list_is_empty'',source_bytes ''x0'']) ''bool'' = None"
  "symbol (SymTab [source_bytes ''MyList'',source_bytes ''MyNil'',source_bytes ''MyCons'',
      source_bytes ''list_is_empty'',source_bytes ''x0'']) ''r#bool'' = None"
  by code_simp+
lemma demo_bool: "decl_type (demo_ge TyBool) [] TyBool = Some TyBool"
  by (simp add: decl_type_def resolve_written_primitive_def demo_ge_def linked_genv_def Let_def
    primitive_fallback_known_def no_shadow List.map_filter_def)

lemma demo_box: "decl_type (demo_ge (TyBox TyBool)) [] (TyBox TyBool) = Some (TyBox TyBool)"
  by (simp add: decl_type_def resolve_written_primitive_def demo_ge_def linked_genv_def Let_def
    primitive_fallback_known_def no_shadow List.map_filter_def)

lemmas poly_demo = demo.is_empty_tv[unfolded append.simps, OF demo_nil demo_cons demo_function demo_decl demo_move]
lemmas bool_tv = poly_demo[where R=rel_bool, OF demo_bool wf_scalars(2)]
lemmas box_bool_tv = poly_demo[where R="rel_box rel_bool", OF demo_box wf_rel_pointer[OF wf_scalars(2)]]

lemma bool_input:
  "input_rel (demo.empty_spec rel_bool) [b] [VCtor [0] 2 [VBool b,VBox 0]]
     (empty_memory\<lparr>heap_cells := [BoxValue (VCtor [0] 1 [])]\<rparr>)"
  by (auto simp: demo.empty_spec_def rel_scalar_def observes_heap_root strong_count_def)

lemma boxed_input:
  "input_rel (demo.empty_spec (rel_box rel_bool)) [b] [VCtor [0] 2 [VBox 1,VBox 0]]
     (empty_memory\<lparr>heap_cells := [BoxValue (VCtor [0] 1 []), BoxValue (VBool b)]\<rparr>)"
  by (auto simp: demo.empty_spec_def box_iff rel_scalar_def observes_heap_root strong_count_def)

end
