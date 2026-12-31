theory TV_Interface
  imports TV_Transfer TV_Callable
begin

section \<open>Execution refinement for functions returning their result\<close>

text \<open>Fix the HOL domain A and the Rust call scope C before validation.
  The two components of q are the arguments vs and initial memory s.
  The two components of r are the return value v and final memory t.
  Out reads only r and E relates q to r independently of the HOL input.
  Target and source coverage are separate obligations.\<close>

definition execution_refinement ::
  "(nat \<Rightarrow> rval list \<Rightarrow> rval action) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> call_scope \<Rightarrow>
   ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> call_scope) \<Rightarrow> ('b \<Rightarrow> rval \<Rightarrow> memory \<Rightarrow> bool) \<Rightarrow>
   (rval list \<Rightarrow> memory \<Rightarrow> rval \<Rightarrow> memory \<Rightarrow> bool) \<Rightarrow> bool" where
  "execution_refinement call A C f I Out E \<longleftrightarrow>
   (\<forall>x vs s. A x \<and> C vs s \<and> I x vs s \<longrightarrow>
      (\<exists>v t. exec (\<lambda>k. call k vs) s v t \<and> Out (f x) v t \<and> E vs s v t))"

text \<open>Embed the three relations into the general specification record.
  Only this adapter adds unused arguments for compatibility.\<close>

definition return_spec ::
  "('a \<Rightarrow> bool) \<Rightarrow> call_scope \<Rightarrow> ('a \<Rightarrow> call_scope) \<Rightarrow> ('b \<Rightarrow> rval \<Rightarrow> memory \<Rightarrow> bool) \<Rightarrow>
   (rval list \<Rightarrow> memory \<Rightarrow> rval \<Rightarrow> memory \<Rightarrow> bool) \<Rightarrow> ('a,'b) fn_spec" where
  "return_spec A C I Out E = \<lparr>fn_domain = A,
    input_rel = (\<lambda>x vs s. C vs s \<and> I x vs s),
    output_rel = (\<lambda>y _ _. Out y), effects = (\<lambda>_. E)\<rparr>"

theorem fn_return_iff:
  "fn_refinement ge p f (return_spec A C I Out E) \<longleftrightarrow>
   execution_refinement (\<lambda>k. eval_call k ge p) A C f I Out E"
  by (simp add: fn_refinement_def fn_pre_def fn_post_def return_spec_def
      execution_refinement_def reaches_def)

lemma return_target_iff:
  "target_covered C (return_spec A C I Out E) \<longleftrightarrow>
    (\<forall>vs s. C vs s \<longrightarrow> (\<exists>x. A x \<and> I x vs s))"
  by (simp add: target_covered_def fn_pre_def return_spec_def)

lemma return_source_iff:
  "source_covered C (return_spec A C I Out E) \<longleftrightarrow>
    (\<forall>x. A x \<longrightarrow> (\<exists>vs s. C vs s \<and> I x vs s))"
  by (simp add: source_covered_def return_spec_def)

theorem refined_call:
  assumes R: "execution_refinement call A C f I Out E"
    and T: "target_covered C (return_spec A C I Out E)" and legal: "C vs s"
  obtains x v t where "A x" "I x vs s" "exec (\<lambda>k. call k vs) s v t"
    "Out (f x) v t" "E vs s v t"
  using R T legal unfolding execution_refinement_def return_target_iff by blast

section \<open>General interfaces for writeback and input-dependent effects\<close>

text \<open>This general interface fixes the full HOL domain. It also supports
  results written through an input reference and effects indexed by a HOL
  input, such as exact allocation counts.\<close>

definition interface where
  "interface C I Out E = \<lparr>fn_domain = (\<lambda>_. True),
    input_rel = (\<lambda>x vs s. C vs s \<and> I x vs s), output_rel = Out, effects = E\<rparr>"

lemma return_spec_full:
  "return_spec (\<lambda>_. True) C I Out E =
   interface C I (\<lambda>y _ _. Out y) (\<lambda>_. E)"
  by (simp add: return_spec_def interface_def)

theorem interface_iff:
  "validates_entry ge p C f (interface C I Out E) \<longleftrightarrow>
   (\<forall>vs s. C vs s \<longrightarrow> (\<exists>x. I x vs s)) \<and>
   (\<forall>vs s. C vs s \<longrightarrow> (\<exists>v t. exec (\<lambda>k. eval_call k ge p vs) s v t \<and>
      (\<forall>x. I x vs s \<longrightarrow> Out (f x) vs s v t \<and> E x vs s v t)))"
proof
  assume a: "validates_entry ge p C f (interface C I Out E)"
  show "(\<forall>vs s. C vs s \<longrightarrow> (\<exists>x. I x vs s)) \<and>
   (\<forall>vs s. C vs s \<longrightarrow> (\<exists>v t. exec (\<lambda>k. eval_call k ge p vs) s v t \<and>
      (\<forall>x. I x vs s \<longrightarrow> Out (f x) vs s v t \<and> E x vs s v t)))"
  proof (intro conjI allI impI)
    fix vs s assume c: "C vs s"
    show "\<exists>x. I x vs s" using a c unfolding validates_entry_def target_covered_def
      by (auto simp: fn_pre_def interface_def)
  next
    fix vs s assume c: "C vs s"
    show "\<exists>v t. exec (\<lambda>k. eval_call k ge p vs) s v t \<and>
      (\<forall>x. I x vs s \<longrightarrow> Out (f x) vs s v t \<and> E x vs s v t)"
      apply (rule validated_all_interpretations[OF a c])
      subgoal for v t by (rule exI[of _ v], rule exI[of _ t]) (auto simp: fn_pre_def interface_def c)
      done
  qed
next
  show "(\<forall>vs s. C vs s \<longrightarrow> (\<exists>x. I x vs s)) \<and>
   (\<forall>vs s. C vs s \<longrightarrow> (\<exists>v t. exec (\<lambda>k. eval_call k ge p vs) s v t \<and>
      (\<forall>x. I x vs s \<longrightarrow> Out (f x) vs s v t \<and> E x vs s v t))) \<Longrightarrow>
   validates_entry ge p C f (interface C I Out E)"
    unfolding validates_entry_def target_covered_def fn_pre_def fn_refinement_def
      fn_post_def reaches_def interface_def
    by (simp only: fn_spec.select_convs fn_pre_def simp_thms) blast
qed

definition value_input where
  "value_input R A x vs s \<longleftrightarrow> (\<exists>v W. vs = [v] \<and> represented R A s W v x)"
definition value_output where
  "value_output R A y vs s v t \<longleftrightarrow> (\<exists>W. represented R A t W v y)"
definition ref_input where
  "ref_input m R A x vs s \<longleftrightarrow> value_input (rel_ref m R) (ref_access m R A) x vs s"
definition writeback where
  "writeback R A y vs s v t \<longleftrightarrow> v = VUnit \<and> ref_input Mut R A y vs t"
definition preserved where
  "preserved Z s t \<longleftrightarrow> mem_extends s t \<and> agrees_on (dependencies Z) s t"

lemma caller_keeps:
  "wf_rel R \<Longrightarrow> stable_resources A \<Longrightarrow> represented R A s Z v x \<Longrightarrow>
    preserved Z s t \<Longrightarrow> represented R A t Z v x"
  by (auto simp: preserved_def intro: represented_frame)

lemma input_loan:
  "ref_input m R A x [VRef m p] s \<longleftrightarrow> (\<exists>W v. located R A s p W v x \<and> (m = Mut \<longrightarrow> \<not> shared_root s p))"
  unfolding ref_input_def value_input_def
  apply (simp only: list.inject simp_thms)
  by (metis borrow end_loan)

theorem update_and_return:
  assumes wf: "wf_rel R" "stable_resources A" and arg: "ref_input Mut R A x [VRef Mut p] s"
    and old: "observes s p = ResVal z" and rhs: "represented R A s W v y"
    and own: "owns_within U z" "ownership_closed U s"
    and sep: "separated {p} (dependencies W)" "separated {p} (dependencies Z)"
    and frame: "resource_ok s Z"
    and avoid: "\<And>h fs. Place (HeapCell h) fs \<in> insert p (dependencies W \<union> dependencies Z) \<Longrightarrow> h \<notin> U"
  obtains t where "run (assign_place p v) s = (ResVal (),t)"
    "writeback R A y [VRef Mut p] s VUnit t" "preserved Z s t"
    "located R A t p W v y" "resource_ok t (rooted p W)"
proof -
  have mode: "\<not> shared_root s p" using arg by (simp add: input_loan)
  have all: "agrees_on (insert p (dependencies W \<union> dependencies Z)) s (drop_value z s)"
    by (rule drop_agrees[OF own avoid])
  have keep: "agrees_on (insert p (dependencies W)) s (drop_value z s)" using all by simp
  obtain t where wr: "run (assign_place p v) s = (ResVal (),t)"
    and r: "located R A t p W v y" and eff: "writes_only p (drop_value z s) t"
    by (rule assign_located[OF wf old mode rhs sep(1) keep]) assumption+
  have valid: "resource_ok (drop_value z s) Z" by (rule resource_frame[OF frame]) (use all in simp)
  have agr: "agrees_on (dependencies Z) (drop_value z s) t"
    by (rule write_agrees[OF eff sep(2)]) (use valid in \<open>simp add: resource_ok_def\<close>)
  have same: "agrees_on (dependencies Z) s t" using agr all unfolding agrees_on_def by auto
  have ext: "mem_extends s t" using eff by (simp add: writes_only_def mem_extends_def)
  show thesis
    apply (rule that[OF wr _ _ r located_ok[OF r]])
     using r mode all eff apply (cases p; case_tac x1)
      apply (auto simp: writeback_def input_loan writes_only_def)[2]
    by (simp add: preserved_def same ext)
qed

section \<open>Linking laws to the selected method body\<close>

definition method_contract where
  "method_contract ge tr ty n ts C f I Out E \<longleftrightarrow>
   (\<exists>m theta decl ps ret b. method_instance ge tr ty n ts = Some (m,theta,decl) \<and>
     check_method_instance (ge\<lparr>block_functions := []\<rparr>) tr ty m theta decl = Some (ps,ret,b) \<and>
     (\<forall>vs s. C vs s \<longrightarrow> (\<exists>x. I x vs s) \<and>
       reaches (\<lambda>k. run_body k (eval_fuel k) (ge\<lparr>block_functions := []\<rparr>) m theta ps b vs) s
       (\<lambda>v u. let t = cleanup_from (length (stack_slots s)) u in
        \<forall>x. I x vs s \<longrightarrow> Out (f x) vs s v t \<and> E x vs s v t)))"

lemma method_contractD:
  assumes method: "method_contract ge tr ty n ts C f I Out E" and c: "C vs s"
  shows "(\<exists>x. I x vs s) \<and> reaches (\<lambda>k. invoke_method k (eval_fuel k) ge tr ty n ts vs) s
    (\<lambda>v t. \<forall>x. I x vs s \<longrightarrow> Out (f x) vs s v t \<and> E x vs s v t)"
  using method unfolding method_contract_def
  apply (elim exE conjE)
  subgoal premises facts for m theta decl ps ret b
    unfolding method_checked_dispatch[OF facts(1,2)]
    apply (rule conjI)
     apply (rule facts(3)[rule_format, OF c, THEN conjunct1])
    apply (rule reaches_finish_call)
    by (rule facts(3)[rule_format, OF c, THEN conjunct2, unfolded Let_def])
  done

theorem checked_instance_contract:
  assumes family: "validates_instances D represents laws
     (\<lambda>ty a. method_contract ge tr ty n ts (C ty) (f a) (I ty a) (Out ty a) (E ty a))"
    and inst: "ty \<in> D" and c: "C ty vs s"
  obtains a v t where "represents ty a" "laws a" "\<exists>x. I ty a x vs s"
    "exec (\<lambda>k. invoke_method k (eval_fuel k) ge tr ty n ts vs) s v t"
    "\<And>x. I ty a x vs s \<Longrightarrow> Out ty a (f a x) vs s v t \<and> E ty a x vs s v t"
proof -
  obtain a where a: "represents ty a" "laws a"
    "method_contract ge tr ty n ts (C ty) (f a) (I ty a) (Out ty a) (E ty a)"
    using family inst unfolding validates_instances_def by blast
  note dispatch = method_contractD[OF a(3) c]
  from dispatch[THEN conjunct2, unfolded reaches_def] show thesis
    apply (elim exE conjE)
    apply (rule that[OF a(1,2) dispatch[THEN conjunct1]])
     apply assumption
    by blast
qed

end
