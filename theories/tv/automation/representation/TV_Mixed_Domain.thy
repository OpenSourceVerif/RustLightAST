theory TV_Mixed_Domain
imports TV_Shape_Domain
begin

section \<open>By-value and shared arguments in the same call\<close>

text \<open>Modes are indexed from zero. Reads reserve both the root
  storing the projection and its reachable boxes. Two reads may overlap.
  Only the footprint of by-value parameters may be retired or returned.\<close>

definition argument_shape where
 "argument_shape borrow P s F G v \<longleftrightarrow>
   (if borrow then F = {} \<and> (\<exists>r ps w H. v = VRef Shared (Place r ps) \<and>
     Option.bind (root_value s r) (project_value ps) = Some w \<and>
     P s H w \<and> G = insert (Place r []) H)
    else G = {} \<and> P s F v)"

primrec mixed_fields ::
 "shape list \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> memory \<Rightarrow> footprint \<Rightarrow> footprint \<Rightarrow> rval list \<Rightarrow> bool"
where
 "mixed_fields [] = (\<lambda>m s F G vs. F = {} \<and> G = {} \<and> vs = [])"
| "mixed_fields (P#Ps) = (\<lambda>m s F G vs. \<exists>v ws A B C D.
      vs = v#ws \<and> F = A \<union> C \<and> G = B \<union> D \<and>
      A \<inter> (C \<union> D) = {} \<and> B \<inter> C = {} \<and>
      argument_shape (m 0) P s A B v \<and> mixed_fields Ps (m \<circ> Suc) s C D ws)"

abbreviation stack_roots where "stack_roots \<equiv> range (\<lambda>i. Place (StackSlot i) [])"

lemma roots_off_stack: "roots_in s F \<Longrightarrow> F \<inter> stack_roots = {}"
 unfolding roots_in_def by auto

lemma mixed_witness:
 assumes "list_all realizable Ps" "unique_fields Ps s H xs"
 shows "\<exists>ts F G vs. mixed_fields Ps m (s\<lparr>stack_slots:=ss@ts\<rparr>) F G vs \<and>
     F \<subseteq> H \<and> G \<subseteq> H \<union> stack_roots"
using assms
proof (induction Ps arbitrary: xs H ss m)
 case Nil
 show ?case by (intro exI[of _ "[]"] exI[of _ "{}"]) simp
next
 case (Cons P Ps)
 obtain v ws A B where sep: "A \<inter> B = {}" and all: "H=A \<union> B"
   and p: "P s A v" and ps: "unique_fields Ps s B ws"
   using Cons.prems(2) unfolding unique_fields.simps unique_cons_def by blast
 have a: "realizable P" and b: "list_all realizable Ps" using Cons.prems(1) by simp_all
 have law: "exclusive_shape P" using a by (simp add: realizable_def)
 have laws: "list_all exclusive_shape Ps" using b by (auto simp: list_all_iff realizable_def)
 have off: "A \<inter> stack_roots = {}" by (rule roots_off_stack[OF box_facts(2)[OF law p]])
 have off': "B \<inter> stack_roots = {}"
   by (rule roots_off_stack[OF box_facts(2)[OF fields_exclusive[OF laws] ps]])
 let ?z = "if m 0 then StackValue v else StackDead"
 obtain ts F G vs where tail: "mixed_fields Ps (m \<circ> Suc) (s\<lparr>stack_slots:=(ss@[?z])@ts\<rparr>) F G vs"
    and owned: "F \<subseteq> B" and reads: "G \<subseteq> B \<union> stack_roots"
   using Cons.IH[OF b ps,of "m \<circ> Suc" "ss@[?z]"] by blast
 let ?s = "s\<lparr>stack_slots:=ss@(?z#ts)\<rparr>"
 have tail': "mixed_fields Ps (m \<circ> Suc) ?s F G vs" using tail by simp
 have here: "P ?s A v" by (rule realize_stack[OF a p])
 show ?case
 proof (cases "m 0")
  case True
  let ?r = "StackSlot (length ss)"
  let ?R = "insert (Place ?r []) A"
  let ?v = "VRef Shared (Place ?r [])"
  have head: "argument_shape (m 0) P ?s {} ?R ?v"
   unfolding argument_shape_def using here by (simp add: True nth_append, blast)
  have root: "Place ?r [] \<in> stack_roots" by auto
  show ?thesis
   apply (rule exI[of _ "?z#ts"],rule exI[of _ F],rule exI[of _ "?R \<union> G"],rule exI[of _ "?v#vs"])
   apply (simp only: mixed_fields.simps)
   apply (rule conjI)
    apply (rule exI[of _ "?v"], rule exI[of _ vs], rule exI[of _ "{}"], rule exI[of _ "?R"], rule exI[of _ F], rule exI[of _ G])
    apply (intro conjI refl head tail' sup_bot_left[symmetric] inf_bot_left)
    using sep off' owned root apply blast
   using owned reads all root by blast
 next
  case False
  have head: "argument_shape (m 0) P ?s A {} v" using here by (simp add: argument_shape_def False)
  show ?thesis
   apply (rule exI[of _ "?z#ts"],rule exI[of _ "A \<union> F"],rule exI[of _ G],rule exI[of _ "v#vs"])
   apply (simp only: mixed_fields.simps)
   apply (rule conjI)
    apply (rule exI[of _ v], rule exI[of _ vs], rule exI[of _ A], rule exI[of _ "{}"], rule exI[of _ F], rule exI[of _ G])
    apply (intro conjI refl head tail' sup_bot_left[symmetric] inf_bot_left)
    using sep owned reads off apply blast
   using owned reads all by blast
 qed
qed

definition mixed_calls where
 "mixed_calls m D vs s \<longleftrightarrow> (\<exists>Ps\<in>D. \<exists>F G. mixed_fields Ps m s F G vs)"
definition mixed_inputs where
 "mixed_inputs m R x vs s \<longleftrightarrow> (\<exists>F G. mixed_fields (R x) m s F G vs)"
definition mixed_values where
 "mixed_values m D R B = interface (mixed_calls m D) (mixed_inputs m R)
   (\<lambda>y _ _ v t. \<exists>H. B y t H v)
   (\<lambda>x vs s v t. \<forall>F G y H. mixed_fields (R x) m s F G vs \<longrightarrow> B y t H v \<longrightarrow>
      settled s F t H \<and> H \<inter> G = {} \<and>
      (\<forall>r. Place r [] \<in> G \<longrightarrow> root_value t r = root_value s r))"

lemma mixed_source:
 assumes family: "covers_arguments D R"
 shows "source_covered (mixed_calls m D) (mixed_values m D R B)"
proof -
 have avail: "\<exists>vs s. mixed_calls m D vs s \<and> mixed_inputs m R x vs s" for x
 proof -
   have real: "list_all realizable (R x)" using family unfolding covers_arguments_def by simp
   obtain s F xs where rep: "unique_fields (R x) s F xs"
     using realize_fields[OF real,of empty_memory] by blast
   obtain ts A G vs where built: "mixed_fields (R x) m (s\<lparr>stack_slots:=[]@ts\<rparr>) A G vs"
     using mixed_witness[OF real rep,of m "[]"] by blast
   have legal: "R x \<in> D" using family unfolding covers_arguments_def by auto
   show ?thesis unfolding mixed_calls_def mixed_inputs_def
     by (rule exI[of _ vs],rule exI[of _ "s\<lparr>stack_slots:=[]@ts\<rparr>"], use legal built in blast)
 qed
 show ?thesis unfolding source_covered_def mixed_values_def interface_def
   by (simp only: fn_spec.select_convs simp_thms, use avail in blast)
qed
lemma mixed_target:
 "covers_arguments D R \<Longrightarrow> target_covered (mixed_calls m D) (mixed_values m D R B)"
 unfolding target_covered_def fn_pre_def mixed_values_def interface_def
 by (simp only: fn_spec.select_convs simp_thms, unfold covers_arguments_def mixed_calls_def mixed_inputs_def, blast)

lemma mixed_pre:
 assumes family: "covers_arguments D R"
     and rep: "mixed_fields (R x) m s F G vs"
 shows "fn_pre (mixed_values m D R B) x vs s"
 unfolding fn_pre_def mixed_values_def interface_def
 apply (simp only: fn_spec.select_convs simp_thms)
 unfolding mixed_calls_def mixed_inputs_def
 using family rep unfolding covers_arguments_def by blast

lemma mixed_disjoint:
 "mixed_fields Ps m s F G vs \<Longrightarrow> F \<inter> G = {}"
proof (induct Ps arbitrary: m F G vs)
 case Nil then show ?case by simp
next
 case (Cons P Ps)
 obtain v ws A B C D where h: "argument_shape (m 0) P s A B v"
   and t: "mixed_fields Ps (m \<circ> Suc) s C D ws"
   and split: "A \<inter> (C \<union> D) = {}" "B \<inter> C = {}" "F=A \<union> C" "G=B \<union> D"
   using Cons.prems by (simp only: mixed_fields.simps, blast)
 have "A \<inter> B = {}" using h by (auto simp: argument_shape_def split: if_splits)
 thus ?case using split Cons.hyps[OF t] by blast
qed
end
