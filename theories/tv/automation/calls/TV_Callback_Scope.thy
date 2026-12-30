theory TV_Callback_Scope
imports TV_Instance_Value
begin

section \<open>First-class callbacks on the Boolean instance\<close>

text \<open>The target supplies a live Rc cell with an intact callable.
  For each bit the result must be uniform across all valid receiver
  placements, including frames added between two calls. No source
  function appears in this requirement.\<close>

definition bit_action where
 "bit_action ge B F v x y \<longleftrightarrow> (\<forall>s p. B s F v \<longrightarrow> observes s p = ResVal v \<longrightarrow>
    (\<exists>t. exec (apply_at ge p v (VBool x)) s (VBool y) t \<and> quiet s t))"

definition usable_callback where
 "usable_callback ge s h \<longleftrightarrow> (\<exists>n v F B.
    at_nat (heap_cells s) h = Some (RcValue (Suc n) v) \<and>
    intact v \<and> is_function v \<and> wf B \<and> B s F v \<and>
    (\<forall>x. \<exists>y. bit_action ge B F v x y))"

lemma bit_callable:
 "bool_fn ge s F v f \<longleftrightarrow> is_function v \<and>
   (\<exists>B. wf B \<and> B s F v \<and> (\<forall>x. bit_action ge B F v x (f x)))"
proof
 assume r: "bool_fn ge s F v f"
 then obtain B where b: "is_function v" "wf B" "B s F v"
    "fn_body ge rel_bool rel_bool (\<lambda>_ _ _ _ _ _. True) (\<lambda>s _ _ t _ _. quiet s t) B F v f"
   unfolding rel_fn_def by blast
 have act: "bit_action ge B F v x (f x)" for x
  proof (unfold bit_action_def, intro allI impI)
    fix u p assume sh: "B u F v" and at: "observes u p = ResVal v"
    have fn: "bool_fn ge u F v f"
      unfolding rel_fn_def by (intro conjI b(1), rule exI[of _ B], intro conjI b sh)
    show "\<exists>t. exec (apply_at ge p v (VBool x)) u (VBool (f x)) t \<and> quiet u t"
      by (rule bool_invoke[OF fn at], blast)
  qed
 show "is_function v \<and> (\<exists>B. wf B \<and> B s F v \<and> (\<forall>x. bit_action ge B F v x (f x)))"
   by (intro conjI b(1), rule exI[of _ B], intro conjI allI b act)
next
 assume "is_function v \<and> (\<exists>B. wf B \<and> B s F v \<and> (\<forall>x. bit_action ge B F v x (f x)))"
 then obtain B where b: "is_function v" "wf B" "B s F v" "\<And>x. bit_action ge B F v x (f x)"
   by blast
 show "bool_fn ge s F v f"
   unfolding rel_fn_def
   apply (rule conjI[OF b(1)], rule exI[of _ B], rule conjI[OF b(2)], rule conjI[OF b(3)])
   unfolding fn_body_def
 proof (intro allI impI)
   fix u p G w x assume sh: "B u F v" and at: "observes u p = ResVal v"
     and a: "rel_bool u G w x" and "True"
   obtain t where step: "exec (apply_at ge p v (VBool x)) u (VBool (f x)) t" and q: "quiet u t"
     using b(4)[of x] sh at unfolding bit_action_def by blast
   have ag: "agrees_on (insert p F) u t" by (rule quiet_agrees[OF q])
      (use wf_use(3)[OF b(2) sh] at in \<open>auto simp: valid_footprint_def\<close>)
   have eq: "w=VBool x" using a by (simp add: rel_scalar_def)
   show "reaches (apply_at ge p v w) u (\<lambda>y t. mem_extends u t \<and> agrees_on (insert p F) u t \<and>
       (\<exists>H. rel_bool t H y (f x) \<and> quiet u t))"
     unfolding eq by (rule reaches_from_exec[OF step], intro conjI quiet_extends[OF q] ag,
       rule exI[of _ "{}"], simp add: rel_scalar_def q)
 qed
qed

lemma usable_callback_iff:
 "usable_callback ge s h \<longleftrightarrow> (\<exists>f F. rel_rc (bool_fn ge) s F (VRc h) f)"
 unfolding usable_callback_def rc_iff bit_callable
 apply (rule iffI)
 subgoal
  apply (elim exE conjE)
  subgoal premises a for n v F B
   proof -
    obtain f where f: "\<forall>x. bit_action ge B F v x (f x)" using choice[OF a(6)] by blast
    show ?thesis
     apply (rule exI[of _ f], rule exI[of _ "insert (heap_root h) F"])
     apply (rule exI[of _ h], rule exI[of _ n], rule exI[of _ v], rule exI[of _ F])
     by (intro conjI refl a, rule exI[of _ B], intro conjI a f)
   qed
  done
 subgoal by (elim exE conjE, simp only: rval.inject, hypsubst, blast)
 done


text \<open>Realize both rows of any Boolean truth table by an actual
  no-capture closure with a branch on its argument.\<close>
abbreviation truth_literal where "truth_literal b \<equiv> Expr (ELit (LBool b)) (Some TyBool)"
abbreviation truth_body where "truth_body i f \<equiv> Expr (EIf (local_bool i)
   (Body [] (Some (truth_literal (f True)))) (Some (truth_literal (f False)))) (Some TyBool)"
abbreviation truth_code where
 "truth_code f \<equiv> code_at [] [] True 0 (truth_body 0 f)"
abbreviation truth_callback where "truth_callback f \<equiv> VClosure (truth_code f) []"

lemma truth_run:
 "tv_expr_at ge (inside [] [] 0 u p []) (truth_body 0 f) (arg_mem ge u x)
       (returns_bool (arg_mem ge u x) (f x))"
 apply (rule tv_if, rule tv_var_copy[where p="arg_place u" and x="VBool x"])
    apply simp
   apply simp
  apply (simp add: parameter_memory_def read_place_def bind_v_def emit_def pure_v_def nth_append)
 apply (cases x)
  apply (simp add: eval_block_def)
  apply (rule tv_block_nil, rule tv_lit[where x="VBool (f True)"], simp add: literal_val_def, simp)
 apply simp
 by (rule tv_lit[where x="VBool (f False)"], simp add: literal_val_def, simp)

lemma truth_rep:
 "bool_fn ge s {} (truth_callback f) f"
 apply (rule bool_closureI[where B="capture_shape (truth_code f) [] []"])
   apply (rule wf_captures, simp)
  apply (simp add: capture_shape_def)
 by (rule truth_run)


section \<open>Coverage for callback prefixes of arbitrary length\<close>

fun callback_scope :: "genv \<Rightarrow> nat \<Rightarrow> call_scope" where
 "callback_scope ge 0 vs s = (\<exists>x. vs=[VBool x])"
| "callback_scope ge (Suc k) vs s = (\<exists>h ws. vs=VRc h#ws \<and>
     count_list ws (VRc h) < strong_count s h \<and> usable_callback ge s h \<and>
     callback_scope ge k ws s)"

definition last_bit where "last_bit x vs (s::memory) \<longleftrightarrow> vs=[VBool x]"
definition with_callback where
 "with_callback ge R a vs s \<longleftrightarrow>
   (\<exists>h ws F. vs=VRc h#ws \<and> rel_rc (bool_fn ge) s F (VRc h) (fst a) \<and> R (snd a) ws s)"

definition callback_family where
 "callback_family ge k R \<longleftrightarrow>
    (\<forall>vs s. callback_scope ge k vs s \<longrightarrow> (\<exists>x. R x vs s)) \<and>
    (\<forall>x pre. \<exists>vs cells. \<forall>s suf. heap_cells s = pre @ cells @ suf \<longrightarrow>
       callback_scope ge k vs s \<and> R x vs s \<and> (\<forall>h. VRc h \<in> set vs \<longrightarrow> length pre \<le> h))"

lemma bit_last: "callback_family ge 0 last_bit"
 unfolding callback_family_def last_bit_def
 apply (intro conjI)
 subgoal by simp
 subgoal apply (intro allI)
  subgoal for x pre by (rule exI[of _ "[VBool x]"], rule exI[of _ "[]"], simp)
  done
 done

lemma family_step:
 fixes R :: "'a \<Rightarrow> call_scope"
 assumes family: "callback_family ge k R"
 shows "callback_family ge (Suc k) (with_callback ge R)"
proof (unfold callback_family_def, intro conjI allI impI)
 fix vs s assume scope: "callback_scope ge (Suc k) vs s"
 then obtain h ws where a: "vs=VRc h#ws" "usable_callback ge s h" "callback_scope ge k ws s"
   by auto
 obtain f F where f: "rel_rc (bool_fn ge) s F (VRc h) f" using a(2) unfolding usable_callback_iff by blast
 obtain x where x: "R x ws s" using family a(3) unfolding callback_family_def by blast
 show "\<exists>b. with_callback ge R b vs s"
   unfolding with_callback_def
   by (rule exI[of _ "(f,x)"],rule exI[of _ h],rule exI[of _ ws],rule exI[of _ F], simp only: fst_conv snd_conv a(1) f x simp_thms)
next
 fix x :: "(bool \<Rightarrow> bool) \<times> 'a" and pre :: heap
 let ?h = "length pre"
 let ?v = "truth_callback (fst x)"
 let ?c = "RcValue 1 ?v"
 let ?p = "pre @ [?c]"
 obtain vs cells where tail: "\<And>s suf. heap_cells s = ?p @ cells @ suf \<Longrightarrow>
     callback_scope ge k vs s \<and> R (snd x) vs s \<and> (\<forall>h. VRc h \<in> set vs \<longrightarrow> length ?p \<le> h)"
   using family[unfolded callback_family_def,THEN conjunct2,THEN spec[where x="snd x"],THEN spec[where x="?p"]] by blast
 show "\<exists>vs cells. \<forall>s suf. heap_cells s = pre @ cells @ suf \<longrightarrow>
       callback_scope ge (Suc k) vs s \<and> with_callback ge R x vs s \<and>
       (\<forall>h. VRc h \<in> set vs \<longrightarrow> length pre \<le> h)"
 proof (intro exI[of _ "VRc ?h#vs"] exI[of _ "?c#cells"] allI impI)
   fix s :: memory and suf :: heap assume st: "heap_cells s = pre @ (?c#cells) @ suf"
   have t: "callback_scope ge k vs s \<and> R (snd x) vs s \<and> (\<forall>h. VRc h \<in> set vs \<longrightarrow> Suc ?h \<le> h)"
     using tail[of s suf] st by simp
   have cell: "at_nat (heap_cells s) ?h = Some ?c" by (simp add: st nth_append)
   have rep: "rel_rc (bool_fn ge) s {heap_root ?h} (VRc ?h) (fst x)"
     unfolding rc_iff
     by (rule exI[of _ ?h], rule exI[of _ 0],rule exI[of _ ?v],rule exI[of _ "{}"],
       simp only: cell truth_rep simp_thms, simp)
   have live: "usable_callback ge s ?h" unfolding usable_callback_iff using rep by blast
   have fresh: "VRc ?h \<notin> set vs" using t by auto
   have absent: "count_list xs a = 0" if "a \<notin> set xs" for a :: rval and xs
     using that by (induction xs) auto
   have count: "count_list vs (VRc ?h) < strong_count s ?h"
     by (simp add: strong_count_def cell absent[OF fresh] del: at_nat.simps)
   show "callback_scope ge (Suc k) (VRc ?h#vs) s \<and> with_callback ge R x (VRc ?h#vs) s \<and>
         (\<forall>h. VRc h \<in> set (VRc ?h#vs) \<longrightarrow> length pre \<le> h)"
    apply (intro conjI)
    subgoal using t count live by auto
    subgoal unfolding with_callback_def using t rep by blast
    subgoal using t by auto
    done
 qed
qed


definition callback_effect where
 "callback_effect x vs s v t \<longleftrightarrow>
    heap_cells t = heap_cells (fold drop_value (rev vs) s) \<and>
    (\<exists>n. stack_slots t = stack_slots s @ replicate n StackDead)"

definition callback_spec where
 "callback_spec ge k R = interface (callback_scope ge k) R
    (\<lambda>b _ _ v _. v = VBool b) callback_effect"

lemma callback_source:
 fixes R :: "'a \<Rightarrow> call_scope"
 assumes family: "callback_family ge k R"
 shows "source_covered (callback_scope ge k) (callback_spec ge k R)"
 unfolding source_covered_def callback_spec_def interface_def
 apply (simp only: fn_spec.select_convs simp_thms)
 apply (intro allI)
 subgoal for x
    apply (rule family[unfolded callback_family_def,THEN conjunct2,THEN spec[where x=x],THEN spec[where x="[]"],THEN exE])
    apply (erule exE)
    subgoal for vs cells
     apply (rule exI[of _ vs],rule exI[of _ "empty_memory\<lparr>heap_cells:=cells\<rparr>"])
     apply (drule spec[where x="empty_memory\<lparr>heap_cells:=cells\<rparr>"])
     apply (drule spec[where x="[]"])
     by simp
    done
 done

lemma callback_target:
 "callback_family ge k R \<Longrightarrow> target_covered (callback_scope ge k) (callback_spec ge k R)"
 by (auto simp: callback_family_def target_covered_def fn_pre_def callback_spec_def interface_def)

end
