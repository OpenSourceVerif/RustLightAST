theory TV_Shape_Witness imports TV_Box_Result "RustLight_TV.TV_Interface"
begin

section \<open>Source-side witnesses for constructors with owned fields\<close>

text \<open>Build values over arbitrary old memory. Freshness and preservation
  allow the next field to use the enlarged memory, even when both
  fields have nonempty footprints.\<close>
definition realizable :: "shape \<Rightarrow> bool" where
 "realizable P \<longleftrightarrow> exclusive_shape P \<and> (\<forall>s. \<exists>t v. box_effect s {} t \<and> fresh_result P s t v)"

lemma realizeE:
 assumes "realizable P"
 obtains t F v where "box_effect s {} t" "P t F v" "F \<subseteq> fresh_heap s"
 using assms unfolding realizable_def fresh_result_def by blast
lemma realize_bit: "realizable (bit_shape b)"
 unfolding realizable_def
 apply (intro conjI bit_exclusive allI)
 subgoal for s by (intro exI[of _ s] exI[of _ "VBool b"]) (auto simp: fresh_result_def box_effect_def shape_of_def rel_scalar_def)
 done
lemma realize_box: "realizable P \<Longrightarrow> realizable (unique_box P)"
 unfolding realizable_def
 by (metis box_exclusive box_result_alloc)

lemma realize_fields:
 assumes "list_all realizable Ps"
 shows "\<exists>t F vs. box_effect s {} t \<and> unique_fields Ps t F vs \<and> F \<subseteq> fresh_heap s"
using assms
proof (induction Ps arbitrary:s)
 case Nil
 show ?case by (intro exI[of _ s] exI[of _ "{}"] exI[of _ "[]"]) (simp add: box_effect_def)
next
 case (Cons P Ps)
 have a: "realizable P" and b: "list_all realizable Ps" using Cons.prems by simp_all
 have law: "exclusive_shape P" using a by (simp add: realizable_def)
 obtain t F v where e: "box_effect s {} t" and p: "P t F v" and f: "F \<subseteq> fresh_heap s"
  by (rule realizeE[OF a])
 obtain u G vs where d: "box_effect t {} u" and q: "unique_fields Ps u G vs" and g: "G \<subseteq> fresh_heap t"
  using Cons.IH[OF b, of t] by blast
 have keep: "P u F v" by (rule box_effect_keep[OF law p d]) simp
 have sep: "F \<inter> G = {}" by (rule roots_apart[OF box_facts(2)[OF law p] g])
 obtain i j where r: "stack_slots t = stack_slots s @ replicate i StackDead"
     "stack_slots u = stack_slots t @ replicate j StackDead" using e d unfolding box_effect_def by blast
 have slots: "stack_slots u = stack_slots s @ replicate (i+j) StackDead" by (simp add: r replicate_add)
 have len: "length (heap_cells s) \<le> length (heap_cells t)" and
     len2: "length (heap_cells t) \<le> length (heap_cells u)" using e d unfolding box_effect_def by blast+
 have same: "at_nat (heap_cells u) j = at_nat (heap_cells t) j" if "j < length (heap_cells s)" for j
   using d[unfolded box_effect_def,THEN conjunct2,THEN conjunct2,rule_format,OF less_le_trans[OF that len]] by simp
 have eff: "box_effect s {} u" using slots order_trans[OF len len2] same e unfolding box_effect_def by metis
 have all: "F \<union> G \<subseteq> fresh_heap s" using len g f unfolding fresh_heap_def by (blast intro: order_trans)
 show ?case
   by (intro exI[of _ u] exI[of _ "F \<union> G"] exI[of _ "v#vs"] conjI eff all)
      (simp only: unique_fields.simps unique_cons_def, use keep sep q in blast)
qed

lemma realize_ctor: "list_all realizable Ps \<Longrightarrow> realizable (unique_ctor p c Ps)"
proof -
 assume a: "list_all realizable Ps"
 have law: "list_all exclusive_shape Ps" using a by (induct Ps) (simp_all add: realizable_def)
 show ?thesis unfolding realizable_def
   apply (intro conjI ctor_exclusive law allI)
   subgoal for s
     using realize_fields[OF a, of s] unfolding fresh_result_def unique_ctor_def by blast
   done
qed
lemma realize_pairE:
 assumes x: "realizable P" and y: "realizable Q"
 obtains s v w F G where "P s F v" "Q s G w" "F \<inter> G = {}"
proof -
 have law: "exclusive_shape P" using x unfolding realizable_def by blast
 obtain t F v where p: "P t F v" by (rule realizeE[OF x, of undefined]) assumption
 obtain u G w where eff: "box_effect t {} u" and q: "Q u G w" and g: "G \<subseteq> fresh_heap t"
   by (rule realizeE[OF y])
 have keep: "P u F v" by (rule box_effect_keep[OF law p eff]) simp
 show ?thesis by (rule that[OF keep q roots_apart[OF box_facts(2)[OF law p] g]])
qed

lemma realize_stack:
 "realizable P \<Longrightarrow> P s F v \<Longrightarrow> P (s\<lparr>stack_slots:=ss\<rparr>) F v"
 unfolding realizable_def by (elim conjE, rule box_facts(3), assumption, assumption, simp)

definition ref_scope where
 "ref_scope C vs s \<longleftrightarrow> (\<exists>r ps v F. vs=[VRef Shared (Place r ps)] \<and>
    Option.bind (root_value s r) (project_value ps)=Some v \<and> C s v F)"
definition ref_input where
 "ref_input R x vs s \<longleftrightarrow> (\<exists>r ps v F. vs=[VRef Shared (Place r ps)] \<and>
    Option.bind (root_value s r) (project_value ps)=Some v \<and> R x s F v)"
definition ref_effect where
 "ref_effect R x vs s w t \<longleftrightarrow>
    (\<exists>k. stack_slots t=stack_slots s @ replicate k StackDead) \<and>
    (\<exists>cs. heap_cells t=heap_cells s @ cs) \<and> ref_input R x vs t"

lemma ref_source:
 assumes exists: "\<And>x. realizable (R x)" and legal: "\<And>x s F v. R x s F v \<Longrightarrow> C s v F"
 shows "source_covered (ref_scope C) (interface (ref_scope C) (ref_input R) out eff)"
proof -
 have "\<exists>vs s. ref_scope C vs s \<and> ref_input R x vs s" for x
 proof -
  obtain s F v where a: "R x s F v" by (rule realizeE[OF exists[of x], where s=undefined]) assumption
  let ?s = "s\<lparr>stack_slots:=[StackValue v]\<rparr>"
  have b: "R x ?s F v" by (rule realize_stack[OF exists a])
  have c: "ref_input R x [VRef Shared (Place (StackSlot 0) [])] ?s"
    unfolding ref_input_def by (intro exI conjI, rule refl, simp, rule b)
  show ?thesis using c unfolding ref_scope_def ref_input_def by (blast dest: legal)
 qed
 then show ?thesis unfolding source_covered_def interface_def by (simp only: fn_spec.select_convs simp_thms)
qed
lemma ref_target:
 assumes covered: "\<And>s v F. C s v F \<Longrightarrow> \<exists>x. R x s F v"
 shows "target_covered (ref_scope C) (interface (ref_scope C) (ref_input R) out eff)"
 unfolding target_covered_def fn_pre_def interface_def
 by (simp only: fn_spec.select_convs simp_thms) (unfold ref_scope_def ref_input_def, blast dest: covered)

end
