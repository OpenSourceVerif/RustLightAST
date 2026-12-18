theory TV_Write_Test
  imports TV_Entry_Test TV_Write
begin

section \<open>Mutable references to readable and writable u32 places\<close>

definition place_calls :: "(int \<Rightarrow> bool) \<Rightarrow> call_scope" where
  "place_calls D vs s \<longleftrightarrow> (\<exists>q a. vs = [VRef Mut q] \<and> D a \<and>
    writable s q \<and> execute (read_place q) s = (ResVal (uint a),s))"

definition place_spec :: "(int \<Rightarrow> bool) \<Rightarrow> (int,int) fn_spec" where
  "place_spec D = \<lparr>fn_domain = D,
    input_rel = (\<lambda>x vs s. \<exists>q. vs = [VRef Mut q] \<and> writable s q \<and> rel_at (rel_int U32) s {q} q x),
    output_rel = (\<lambda>y vs s v t. v = VUnit \<and> (\<exists>q. vs = [VRef Mut q] \<and> observes t q = ResVal (uint y))),
    effects = (\<lambda>x vs s v t. \<exists>q. vs = [VRef Mut q] \<and> writes_only q s t)\<rparr>"

text \<open>Readable stack and Box places satisfy the write permission.
  An Rc payload is readable but cannot serve as a mutable argument.\<close>

lemma read_write_iff:
  assumes "execute (read_place q) s = (ResVal x,s)"
  shows "writable s q \<longleftrightarrow> \<not> shared_root s q"
proof -
  obtain a ps where q: "q = Place a ps" by (cases q) auto
  have "observes s (Place a ps) = ResVal x" using assms by (simp add: observes_def q)
  then show ?thesis unfolding q by (cases a) (auto simp: observed_value option_success split: if_splits)
qed

lemma place_calls_iff:
  "place_calls D vs s \<longleftrightarrow> (\<exists>q a. vs = [VRef Mut q] \<and> D a \<and>
    \<not> shared_root s q \<and> execute (read_place q) s = (ResVal (uint a),s))"
  unfolding place_calls_def using read_write_iff by blast

lemma rc_not_mutable:
  assumes "at_nat (heap_cells s) h = Some (RcValue n v)"
  shows "\<not> place_calls D [VRef Mut (Place (HeapCell h) fs)] s"
  using rc_read_only(1)[OF assms] by (auto simp: place_calls_def)

lemma place_coverage:
  "target_covered (place_calls D) (place_spec D)"
  "source_covered (place_calls D) (place_spec D)"
  subgoal by (auto simp: target_covered_def fn_pre_def place_spec_def place_calls_def observes_read)
  subgoal unfolding source_covered_def
  proof (intro allI impI)
    fix x assume "fn_domain (place_spec D) x"
    then show "\<exists>vs s. place_calls D vs s \<and> input_rel (place_spec D) x vs s"
      by (intro exI[of _ "[VRef Mut (slot 0)]"]
                exI[of _ "empty_memory\<lparr>stack_slots := [StackValue (uint x)]\<rparr>"])
         (auto simp: place_spec_def place_calls_def observes_read[symmetric] observes_slot)
  qed
  done

lemma parameter_observation:
  assumes read: "observes s q = ResVal w"
  shows "observes (parameter_memory ge ty v s) q = ResVal w"
proof -
  obtain a ps where p: "q = Place a ps" by (cases q) auto
  have "root_value (parameter_memory ge ty v s) a = root_value s a"
    using observes_has_root[OF read[unfolded p]] by (cases a)
      (auto simp: parameter_memory_def nth_append split: if_splits)
  then show ?thesis using read[unfolded p] unfolding p by (metis observes_root_cong)
qed

lemma parameter_writable:
  assumes "writable s q"
  shows "writable (parameter_memory ge ty v s) q"
proof -
  obtain a ps where q: "q = Place a ps" by (cases q) auto
  have alive: "live s a" using writable_live[OF assms[unfolded q]] .
  have eq: "root_value (parameter_memory ge ty v s) a = root_value s a"
    using alive by (cases a) (auto simp: parameter_memory_def nth_append split: if_splits)
  show ?thesis using eq assms[unfolded q] unfolding q
    by (cases a) (simp_all add: strong_count_def parameter_memory_def nth_append split: if_splits)
qed

lemma parameter_write:
  "writes_only q (parameter_memory ge ty v s) t \<Longrightarrow> writes_only q s t"
proof -
  let ?m = "parameter_memory ge ty v s"
  assume step: "writes_only q ?m t"
  have ext: "mem_extends s ?m" by (simp add: mem_extends_def parameter_memory_def)
  have "mem_extends s t" using step ext unfolding writes_only_def by (blast intro: mem_extends_trans)
  moreover have "observes t p = observes s p" if d: "\<not> overlaps q p" and r: "observes s p = ResVal x" for p x
  proof -
    have obs: "observes ?m p = ResVal x" by (rule parameter_observation[OF r])
    have "observes t p = observes ?m p" using step d obs unfolding writes_only_def by blast
    then show ?thesis by (simp add: r obs)
  qed
  moreover have "\<forall>h. strong_count t h = strong_count s h"
    using step by (simp add: writes_only_def strong_count_def parameter_memory_def)
  ultimately show ?thesis unfolding writes_only_def by blast
qed

theorem by_place_correct:
  assumes ctx: "linked_context ge p = Some (ge,[],bump_decl name x uid)"
    and ty: "decl_type ge [] mty = Some mty"
  shows "validates_entry ge p (place_calls succ_domain) successor (place_spec succ_domain)"
proof (rule validates_entryI[OF place_coverage(1)], rule fn_refinementI)
  fix a vs s
  assume dom: "fn_domain (place_spec succ_domain) a" and pre: "input_rel (place_spec succ_domain) a vs s"
  obtain q where vs: "vs = [VRef Mut q]" and cell: "observes s q = ResVal (uint a)" and can_write: "writable s q"
    using pre by (auto simp: place_spec_def)
  have add_ok: "eval_bop OpAdd (uint a) (uint 1) = ResVal (uint (successor a))"
    using dom by (intro checked_succ) (simp_all add: place_spec_def)
  let ?m = "parameter_memory ge mty (VRef Mut q) s"
  have seen: "observes ?m q = ResVal (uint a)" by (rule parameter_observation[OF cell])
  have before: "execute (read_place q) ?m = (ResVal (uint a),?m)" using seen by (simp add: observes_read)
  have allowed: "writable ?m q" by (rule parameter_writable[OF can_write])
  obtain t where wr: "execute (write_place q (uint (successor a))) ?m = (ResVal (),t)"
    and result: "observes t q = ResVal (uint (successor a))" and eff: "writes_only q ?m t"
    by (rule write_effect[OF allowed, where y="uint (successor a)"]) simp
  have shape: "length (stack_slots t) = length (stack_slots ?m) \<and>
      drop (length (stack_slots s)) (stack_slots t) = [StackMoved,StackValue (VRef Mut q)]"
  proof -
    obtain root path where eq: "q = Place root path" by (cases q) auto
    show ?thesis using wr[unfolded eq] observes_has_root[OF cell[unfolded eq]]
      unfolding eq by (cases root) (auto simp: parameter_memory_def list_update_append
        split: option.splits if_splits)
  qed
  have no_tmp: "cleanup_from (length (stack_slots ?m)) t = t"
    by (rule cleanup_unchanged) (simp add: shape)
  have exit: "cleanup_from (length (stack_slots s)) t = retire_from (length (stack_slots s)) t"
    using shape by (simp add: cleanup_from_def)
  have post: "fn_post (place_spec succ_domain) a (successor a) vs s VUnit (retire_from (length (stack_slots s)) t)"
    using result retire_writes_only[OF parameter_write[OF eff]]
    by (simp add: fn_post_def place_spec_def vs retire_observation[OF cell])
  show "tv_call_at ge p vs s (fn_post (place_spec succ_domain) a (successor a) vs s)"
    unfolding vs
    apply (rule tv_fn_one[OF ctx[unfolded bump_decl_def] ty], simp)
    unfolding eval_block_def
    apply (simp add: Let_def)
    apply (rule tv_block_cons, rule tv_stmt_expr, rule tv_assign_op, rule tv_lit[OF literal_u32(1)])
    apply (rule tv_place_deref, rule tv_place_var, simp add: parameter_frame_def empty_frame_def)
    apply (rule exI[of _ "VRef Mut q"], rule exI[of _ "q"], intro conjI)
      apply (simp add: call_store_simps)
     apply simp
    apply (rule exI[of _ "uint a"], rule exI[of _ "uint (successor a)"], rule exI[of _ t], intro conjI)
       apply (rule before)
      apply (rule add_ok)
     apply (rule wr)
    apply (rule tv_block_nil)
    using post by (simp add: vs no_tmp exit)
qed

theorem bump_places_validated:
  "validates_entry entry_env [entry_id ''bump''] (place_calls succ_domain)
    successor (place_spec succ_domain)"
  by (rule by_place_correct[OF fixture[THEN conjunct2, THEN conjunct1]])
     (rule entry_facts[THEN conjunct2, THEN conjunct2, THEN conjunct1])

end
