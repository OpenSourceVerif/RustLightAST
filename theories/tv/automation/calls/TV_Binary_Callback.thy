theory TV_Binary_Callback
imports TV_Callback_Scope TV_Mixed_Domain
begin

abbreviation apply_bits where
 "apply_bits ge p v x y \<equiv> (\<lambda>k. apply_value k (eval_fuel k) ge p v [VBool x,VBool y])"
abbreviation bit_parameters where
 "bit_parameters \<equiv> [(PVar Shared (Local (AstIndex 0) (AstIndex 0)),TyBool),(PVar Shared (Local (AstIndex 1) (AstIndex 1)),TyBool)]"
abbreviation two_body where
 "two_body f \<equiv> Expr (EIf (local_bool (AstIndex 0))
   (Body [] (Some (truth_body (AstIndex 1) (f True))))
   (Some (truth_body (AstIndex 1) (f False)))) (Some TyBool)"
abbreviation table2 where
 "table2 f \<equiv> VClosure (ClosureCode [] [] [] True bit_parameters (two_body f)) []"
abbreviation two_slots where
 "two_slots s ge x \<equiv> [(AstIndex 0,arg_place s),(AstIndex 1,arg_place (arg_mem ge s x))]"
lemma enter_bits:
 "exec (\<lambda>k. bind_args k ge bit_parameters [VBool x,VBool y]) s
    (two_slots s ge x) (arg_mem ge (arg_mem ge s x) y)"
 apply (rule exec_shift)
 by (simp add: exec_def bind_args_def bind_value_def commit_bindings_def read_or_move_def
    move_place_def read_place_def alloc_slot_def bind_v_def pure_v_def emit_def parameter_memory_def
    nth_append list_update_append)
abbreviation bit_env where
 "bit_env s ge x \<equiv> \<lparr>variables=two_slots s ge x,lexical_module=[],tenv=[]\<rparr>"
lemma second_bit:
 "tv_expr_at ge (bit_env s ge x) (truth_body (AstIndex 1) g) (arg_mem ge (arg_mem ge s x) y)
       (\<lambda>v t. v=VBool (g y) \<and> t=arg_mem ge (arg_mem ge s x) y)"
 apply (rule tv_if, rule tv_var_copy[where p="arg_place (arg_mem ge s x)" and x="VBool y"])
    apply simp
   apply simp
  apply (simp add: parameter_memory_def read_place_def bind_v_def emit_def pure_v_def nth_append)
 apply (cases y)
  apply (simp add: eval_block_def)
  apply (rule tv_block_nil, rule tv_lit[where x="VBool (g True)"],simp add: literal_val_def,simp)
 apply simp
 by (rule tv_lit[where x="VBool (g False)"],simp add: literal_val_def,simp)

lemma run_bits:
 "tv_expr_at ge (bit_env s ge x) (two_body f) (arg_mem ge (arg_mem ge s x) y)
     (\<lambda>v t. v=VBool (f x y) \<and> t=arg_mem ge (arg_mem ge s x) y)"
 apply (rule tv_if, rule tv_var_copy[where p="arg_place s" and x="VBool x"])
    apply simp
   apply simp
  apply (simp add: parameter_memory_def read_place_def bind_v_def emit_def pure_v_def nth_append)
 apply (cases x)
  apply (simp add: eval_block_def)
  apply (rule tv_block_nil,rule reaches_weaken[OF second_bit],simp)
 by (simp,rule second_bit)
lemma table2_run:
 "reaches (apply_bits ge p (table2 f) x y) s (returns_bool s (f x y))"
 unfolding move_closure_call
 apply (rule reaches_finish_call,rule reaches_bind,rule reaches_from_exec,rule enter_bits)
 apply (simp only: Let_def list.map append_Nil2 eval_expr_def[symmetric])
 apply (rule reaches_catch,rule reaches_weaken[OF run_bits])
 apply (elim conjE, intro conjI, assumption)
 apply hypsubst
 unfolding quiet_def
 by (intro conjI, simp add: cleanup_from_def retire_from_def parameter_memory_def, rule exI[of _ "4"], simp add: cleanup_from_def retire_from_def parameter_memory_def numeral_eq_Suc)

section \<open>Public calls with a pure binary function and one owned value\<close>

definition bit2_action where
 "bit2_action ge B F v x y z \<longleftrightarrow> (\<forall>s p. B s F v \<longrightarrow> observes s p = ResVal v \<longrightarrow>
     reaches (apply_bits ge p v x y) s (returns_bool s z))"
definition safe_retirement where
 "safe_retirement s F h \<longleftrightarrow> (\<forall>i. i \<noteq> h \<longrightarrow> heap_root i \<notin> F \<longrightarrow>
    at_nat (heap_cells (drop_value (VRc h) s)) i = at_nat (heap_cells s) i)"
definition receiver2 where
 "receiver2 s h B F v \<longleftrightarrow> (\<exists>n. at_nat (heap_cells s) h = Some (RcValue (Suc n) v)) \<and>
    intact v \<and> is_function v \<and> wf B \<and> B s F v \<and> roots_in s F \<and> heap_root h \<notin> F \<and> safe_retirement s F h"
definition binary_calls where
 "binary_calls ge D vs s \<longleftrightarrow> (\<exists>h w P G B F v. vs=[VRc h,w] \<and> P \<in> D \<and> P s G w \<and>
     G \<inter> insert (heap_root h) F = {} \<and> receiver2 s h B F v \<and>
     (\<forall>x y. \<exists>z. bit2_action ge B F v x y z))"
definition binary_inputs where
 "binary_inputs ge R a vs s \<longleftrightarrow> (\<exists>h w G B F v. vs=[VRc h,w] \<and> R (snd a) s G w \<and>
     G \<inter> insert (heap_root h) F = {} \<and> receiver2 s h B F v \<and>
     (\<forall>x y. bit2_action ge B F v x y (fst a x y)))"

lemma binary_iff:
 assumes c: "covers_shapes D R"
 shows "binary_calls ge D vs s \<longleftrightarrow> (\<exists>a. binary_inputs ge R a vs s)"
proof
 assume "binary_calls ge D vs s"
 then obtain h w P G B F v where p: "vs=[VRc h,w]" "P\<in>D" "P s G w"
    "G \<inter> insert (heap_root h) F = {}" "receiver2 s h B F v"
    "\<forall>x y. \<exists>z. bit2_action ge B F v x y z"
    unfolding binary_calls_def by blast
 obtain t where t: "P=R t" using c p(2) unfolding covers_shapes_def by blast
 have "\<forall>x. \<exists>g. \<forall>y. bit2_action ge B F v x y (g y)" using p(6) by (meson choice)
 then obtain f where f: "\<forall>x y. bit2_action ge B F v x y (f x y)" by metis
 show "\<exists>a. binary_inputs ge R a vs s"
   apply (rule exI[of _ "(f,t)"],unfold binary_inputs_def)
   apply (rule exI[of _ h],rule exI[of _ w],rule exI[of _ G],rule exI[of _ B],rule exI[of _ F],rule exI[of _ v])
   using p(1,3,4,5) f t by simp
next
 assume "\<exists>a. binary_inputs ge R a vs s"
 then obtain a h w G B F v where p: "vs=[VRc h,w]" "R (snd a) s G w"
    "G \<inter> insert (heap_root h) F = {}" "receiver2 s h B F v"
    "\<forall>x y. bit2_action ge B F v x y (fst a x y)"
   unfolding binary_inputs_def by blast
 have inD: "R (snd a) \<in> D" using c unfolding covers_shapes_def by auto
 show "binary_calls ge D vs s" unfolding binary_calls_def
   apply (rule exI[of _ h],rule exI[of _ w],rule exI[of _ "R (snd a)"],rule exI[of _ G],
          rule exI[of _ B],rule exI[of _ F],rule exI[of _ v])
   using p inD by blast
qed
lemma binary_target:
 "covers_shapes D R \<Longrightarrow>
  target_covered (binary_calls ge D) (interface (binary_calls ge D) (binary_inputs ge R) out eff)"
 unfolding target_covered_def fn_pre_def interface_def
 by (simp only: fn_spec.select_convs simp_thms,blast dest: binary_iff[THEN iffD1])

lemma fresh_table:
 assumes cell: "at_nat (heap_cells s) 0 = Some (RcValue 1 (table2 f))"
 shows "receiver2 s 0 (capture_shape (ClosureCode [] [] [] True bit_parameters (two_body f)) [] []) {} (table2 f)"
proof -
 have head: "heap_cells s \<noteq> []" using cell by auto
 have own: "safe_retirement s {} 0"
   unfolding safe_retirement_def
   using cell head
   by (cases "heap_cells s") (auto simp: drop_value_def release_one_def strong_count_def free_cell_def split: nat.splits)
 show ?thesis unfolding receiver2_def
   apply (intro conjI)
   apply (rule exI[of _ 0],use cell in simp)
   apply simp
   apply simp
   apply (rule wf_captures,simp)
   apply (simp add: capture_shape_def)
   apply (simp add: roots_in_def)
   apply simp
   by (rule own)
qed

lemma binary_source:
 assumes c: "covers_shapes D R"
 shows "source_covered (binary_calls ge D) (interface (binary_calls ge D) (binary_inputs ge R) out eff)"
proof -
 have avail: "\<exists>vs s. binary_inputs ge R a vs s" for a
 proof -
  let ?f = "fst a"
  let ?m = "empty_memory\<lparr>heap_cells:=[RcValue 1 (table2 ?f)]\<rparr>"
  have r: "realizable (R (snd a))" using c by (simp add: covers_shapes_def)
  obtain s G w where eff: "box_effect ?m {} s" and p: "R (snd a) s G w" and fresh: "G \<subseteq> fresh_heap ?m"
    by (rule realizeE[OF r])
  have cell: "at_nat (heap_cells s) 0 = Some (RcValue 1 (table2 ?f))"
   using eff[unfolded box_effect_def,THEN conjunct2,THEN conjunct2,rule_format,of 0] by simp
  have sep: "G \<inter> insert (heap_root 0) {} = {}" using fresh by (auto simp: fresh_heap_def)
  show ?thesis
   apply (rule exI[of _ "[VRc 0,w]"],rule exI[of _ s],unfold binary_inputs_def)
   apply (rule exI[of _ 0],rule exI[of _ w],rule exI[of _ G])
   apply (rule exI[of _ "capture_shape (ClosureCode [] [] [] True bit_parameters (two_body ?f)) [] []"])
   apply (rule exI[of _ "{}"],rule exI[of _ "table2 ?f"])
   by (intro conjI refl p sep fresh_table[OF cell] allI, unfold bit2_action_def, intro allI impI table2_run)
 qed
 show ?thesis unfolding source_covered_def interface_def
  by (simp only: fn_spec.select_convs simp_thms binary_iff[OF c],use avail in blast)
qed
end
