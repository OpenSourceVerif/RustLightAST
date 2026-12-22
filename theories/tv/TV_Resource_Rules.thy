theory TV_Resource_Rules
  imports TV_Resources TV_List_Rep TV_Write TV_Operations
begin

section \<open>Local resources attached to an interpretation\<close>

definition stable_resources :: "'a resource_rel \<Rightarrow> bool" where
  "stable_resources A \<longleftrightarrow> (\<forall>s W v x t. A s W v x \<longrightarrow> agrees_on (dependencies W) s t \<longrightarrow>
     mem_extends s t \<longrightarrow> A t W v x)"

lemma stableD:
  "stable_resources A \<Longrightarrow> A s W v x \<Longrightarrow> agrees_on (dependencies W) s t \<Longrightarrow>
    mem_extends s t \<Longrightarrow> A t W v x"
  unfolding stable_resources_def by blast

lemma resource_frame:
  "resource_ok s W \<Longrightarrow> agrees_on (dependencies W) s t \<Longrightarrow> resource_ok t W"
  unfolding resource_ok_def valid_footprint_def agrees_on_def by metis

lemma represented_frame:
  "wf_rel R \<Longrightarrow> stable_resources A \<Longrightarrow> represented R A s W v x \<Longrightarrow>
   agrees_on (dependencies W) s t \<Longrightarrow> mem_extends s t \<Longrightarrow> represented R A t W v x"
  unfolding represented_def by (blast intro: wf_frame stableD resource_frame)

lemma stable_represented:
  "wf_rel R \<Longrightarrow> stable_resources A \<Longrightarrow> stable_resources (represented R A)"
  unfolding stable_resources_def[of "represented R A"] by (blast intro: represented_frame)

lemma represented_clone_frame:
  "wf_rel R \<Longrightarrow> stable_resources A \<Longrightarrow> represented R A s W v x \<Longrightarrow>
   clone_frame s t \<Longrightarrow> represented R A t W v x"
  apply (rule represented_frame[where s=s])
  by (auto simp: represented_def resource_ok_def mem_extends_def intro: clone_agrees_places)
     (auto simp: clone_frame_def)

definition fixed_access :: "(footprint \<Rightarrow> resources) \<Rightarrow> 'a value_rel \<Rightarrow> 'a resource_rel" where
  "fixed_access mode R s W v x \<longleftrightarrow> W = mode (dependencies W) \<and> R s (dependencies W) v x"

abbreviation owned_value where "owned_value R \<equiv> fixed_access own_places R"
abbreviation shared_value where "shared_value R \<equiv> fixed_access shared_places R"

lemma stable_fixed: "wf_rel R \<Longrightarrow> stable_resources (fixed_access mode R)"
  unfolding stable_resources_def fixed_access_def by (blast intro: wf_frame)

lemma deps_modes[simp]:
  "dependencies (own_places F) = F" "dependencies (mut_places F) = F"
  "dependencies (shared_places F) = F"
  by (simp_all add: dependencies_def exclusive_def)

lemma fixed_accessI:
  assumes "wf_rel R" "R s F v x"
  shows "represented R (owned_value R) s (own_places F) v x"
    "represented R (shared_value R) s (shared_places F) v x"
  using wf_rel_facts[OF assms] assms(2)
  by (simp_all add: represented_def fixed_access_def resource_ok_def exclusive_def separated_def)

lemma stable_pair:
  "stable_resources A \<Longrightarrow> stable_resources B \<Longrightarrow> stable_resources (resource_pair A B)"
  unfolding stable_resources_def[of "resource_pair A B"] resource_pair_def
  by (auto simp only: dependencies_join agrees_union) (blast intro: stableD)

lemma stable_list:
  assumes stable: "stable_resources A"
  shows "stable_resources (resource_list adt z c A)"
  unfolding stable_resources_def resource_list_def
proof (intro allI impI)
  fix s W v xs t
  assume a: "list_resources adt z c A xs s W v" and agr: "agrees_on (dependencies W) s t"
    and ext: "mem_extends s t"
  show "list_resources adt z c A xs t W v"
    using a agr
    apply (induction xs arbitrary: W v)
    by (auto simp: dependencies_join) (blast intro: stableD[OF stable _ _ ext])+
qed

section \<open>Owning a place and borrowing its contents\<close>

definition located :: "'a value_rel \<Rightarrow> 'a resource_rel \<Rightarrow> memory \<Rightarrow> place \<Rightarrow> resources \<Rightarrow> rval \<Rightarrow> 'a \<Rightarrow> bool" where
  "located R A s p W v x \<longleftrightarrow> observes s p = ResVal v \<and>
     represented R A s W v x \<and> separated {p} (dependencies W)"

definition rooted :: "place \<Rightarrow> resources \<Rightarrow> resources" where "rooted p W = join_resources (own_places {p}) W"

lemma deps_root[simp]: "dependencies (rooted p W) = insert p (dependencies W)"
  by (simp add: rooted_def dependencies_join)

lemma root_compatible:
  "compatible (own_places {p}) W \<longleftrightarrow> separated {p} (dependencies W)"
  unfolding compatible_def by (auto simp: dependencies_def exclusive_def separated_def
      intro: overlap_sym)

lemma located_ok:
  "located R A s p W v x \<Longrightarrow> resource_ok s (rooted p W)"
  unfolding located_def rooted_def represented_def
  by (intro resource_join) (auto simp: root_compatible resource_ok_def exclusive_def separated_def)

lemma located_read:
  "located R A s p W v x \<Longrightarrow> execute (read_place p) s = (ResVal v,s) \<and>
   rel_at R s (dependencies (rooted p W)) p x \<and> represented R A s W v x"
  by (auto simp: located_def represented_def rel_at_def observes_read[symmetric])

definition box_access where
  "box_access R A s U b x \<longleftrightarrow> (\<exists>h W v. b = VBox h \<and> U = rooted (heap_root h) W \<and>
     \<not> shared_root s (heap_root h) \<and> located R A s (heap_root h) W v x)"

lemma stable_box:
  "wf_rel R \<Longrightarrow> stable_resources A \<Longrightarrow> stable_resources (box_access R A)"
  unfolding stable_resources_def[of "box_access R A"] box_access_def located_def
  by (auto simp only: deps_root agrees_insert) (blast intro: represented_frame)

lemma box_accessI:
  assumes a: "located R A s (heap_root h) W v x" and b: "strong_count s h = 0"
  shows "represented (rel_box R) (box_access R A) s (rooted (heap_root h) W) (VBox h) x"
  using a b located_ok[OF a]
  by (auto simp: represented_def box_iff box_access_def located_def)

fun loan :: "mut \<Rightarrow> place \<Rightarrow> resources \<Rightarrow> resources" where
  "loan Shared p W = shared_places (insert p (dependencies W))"
| "loan Mut p W = \<lparr>owned = {}, borrowed_mut = insert p (exclusive W), shared = shared W\<rparr>"

lemma deps_loan[simp]: "dependencies (loan m p W) = insert p (dependencies W)"
  by (cases m) (auto simp: dependencies_def exclusive_def)

lemma loan_ok:
  "located R A s p W v x \<Longrightarrow> resource_ok s (loan m p W)"
  by (cases m; simp only: resource_ok_def deps_loan valid_simps finite_insert;
      auto simp: located_def represented_def resource_ok_def dependencies_def exclusive_def separated_def)

lemma loan_compatible:
  "compatible (rooted p W) Z \<Longrightarrow> compatible (loan m p W) Z"
  by (cases m) (auto simp: compatible_def rooted_def join_resources_def dependencies_def exclusive_def separated_def)

lemma loan_conflict:
  "\<not> compatible (rooted p W) (loan m p W)"
  "\<not> compatible (loan Mut p W) (loan m p W)"
  by (cases m; auto simp: compatible_def rooted_def join_resources_def
      dependencies_def exclusive_def separated_def)+

definition ref_access where
  "ref_access m R A s U b x \<longleftrightarrow> (\<exists>p W v. b = VRef m p \<and> U = loan m p W \<and>
      (m = Mut \<longrightarrow> \<not> shared_root s p) \<and> located R A s p W v x)"

lemma stable_ref:
  "wf_rel R \<Longrightarrow> stable_resources A \<Longrightarrow> stable_resources (ref_access m R A)"
  unfolding stable_resources_def[of "ref_access m R A"] ref_access_def located_def
  by (auto simp only: deps_loan agrees_insert) (blast intro: represented_frame)+

lemma borrow:
  assumes a: "located R A s p W v x" and mode: "m = Mut \<Longrightarrow> \<not> shared_root s p"
  shows "represented (rel_ref m R) (ref_access m R A) s (loan m p W) (VRef m p) x"
  using a mode loan_ok[OF a, of m]
  by (auto simp: represented_def ref_iff rel_at_def ref_access_def located_def)

lemma end_loan:
  assumes "represented (rel_ref m R) (ref_access m R A) s U (VRef m p) x"
  obtains W v where "U = loan m p W" "located R A s p W v x"
    "resource_ok s (rooted p W)" "execute (read_place p) s = (ResVal v,s)"
    "m = Mut \<Longrightarrow> \<not> shared_root s p"
proof -
  from assms obtain W v where e: "U = loan m p W" "located R A s p W v x"
    "m = Mut \<Longrightarrow> \<not> shared_root s p" by (auto simp: represented_def ref_access_def)
  show thesis by (rule that[OF e(1,2) located_ok[OF e(2)] _ e(3)])
    (use located_read[OF e(2)] in blast)
qed

lemma reborrow:
  assumes "represented (rel_mut_ref R) (ref_access Mut R A) s U (VRef Mut p) x"
  obtains W where "U = loan Mut p W"
    "represented (rel_ref m R) (ref_access m R A) s (loan m p W) (VRef m p) x"
    "\<not> compatible U (loan m p W)"
proof -
  obtain W v where facts: "U = loan Mut p W" "located R A s p W v x" "\<not> shared_root s p"
    by (rule end_loan[OF assms]) auto
  show thesis
    apply (rule that[of W])
      apply (rule facts(1))
     apply (rule borrow[OF facts(2)], rule facts(3))
    by (simp only: facts(1) loan_conflict simp_thms)
qed


section \<open>Heterogeneous fields with a resource witness per component\<close>

text \<open>A field can use any HOL type. Fix its W before applying shape_of.
  Certified fields can then be used directly by tuple_shape, struct_shape,
  ctor_shape and capture_shape. An empty footprint also represents scalars.\<close>

definition with_resources where
  "with_resources R A W s F v x \<longleftrightarrow> F = dependencies W \<and> represented R A s W v x"

lemma wf_with_resources:
  "wf_rel R \<Longrightarrow> stable_resources A \<Longrightarrow> wf_rel (with_resources R A W)"
  unfolding wf_rel_def[of "with_resources R A W"] with_resources_def
  apply (intro allI impI, elim conjE, hypsubst)
  apply (intro conjI)
     apply (meson represented_def wf_intact)
    apply (meson represented_def resource_ok_def)
   apply (meson represented_def resource_ok_def)
  by (intro allI impI, rule conjI, rule refl, rule represented_frame, assumption+)

lemma certified_field:
  "wf_rel R \<Longrightarrow> stable_resources A \<Longrightarrow> wf (shape_of (with_resources R A W) x)"
  by (rule shape_of_wf, rule wf_with_resources)

inductive assemble :: "memory \<Rightarrow> shape list \<Rightarrow> rval list \<Rightarrow> resources \<Rightarrow> bool" where
  empty: "assemble s [] [] (own_places {})"
| field: "P s (dependencies (L::resources)) v \<Longrightarrow> resource_ok s L \<Longrightarrow> assemble s Ps vs H \<Longrightarrow> compatible L H \<Longrightarrow>
    assemble s (P # Ps) (v # vs) (join_resources L H)"

lemma assemble_field:
  "represented R A s (L::resources) v x \<Longrightarrow> assemble s Ps vs H \<Longrightarrow> compatible L H \<Longrightarrow>
    assemble s (shape_of (with_resources R A L) x # Ps) (v # vs) (join_resources L H)"
  by (rule assemble.field) (auto simp: shape_of_def with_resources_def represented_def)

lemma assembled_fields:
  "assemble s Ps vs W \<Longrightarrow> fields_of Ps s (dependencies W) vs \<and> resource_ok s W"
proof (induction rule: assemble.induct)
  case empty then show ?case by (simp add: resource_ok_def exclusive_def separated_def)
next
  case field then show ?case
    by (auto simp: dependencies_join intro: resource_join)
qed

lemma assembled_layout:
  assumes a: "assemble s Ps vs W"
  shows "tuple_shape Ps s (dependencies W) (VTuple vs)"
    "ctor_shape adt tag Ps s (dependencies W) (VCtor adt tag vs)"
    "distinct (map fst fs) \<Longrightarrow> map snd fs = vs \<Longrightarrow>
       struct_shape adt (map fst fs) Ps s (dependencies W) (VStruct adt fs)"
  using assembled_fields[OF a] by (simp_all add: tuple_shape_def ctor_shape_def struct_shape_def)

abbreviation rel_bytes where "rel_bytes \<equiv> rel_scalar VStr"
lemma bytes_wf: "wf_rel rel_bytes" "unique_rel rel_bytes" "clone_rel rel_bytes fresh_clone"
  apply (rule wf_rel_scalar, simp)
  apply (rule unique_rel_scalar, simp add: inj_def)
  unfolding clone_rel_def rel_scalar_def fresh_clone_def
  apply (intro allI impI)
  subgoal for s F v x
    apply (rule exI[of _ "VStr x"], rule exI[of _ s], rule exI[of _ "{}"])
    by (elim conjE, hypsubst, rule conjI, rule runs_shift) (simp_all add: pure_v_def emit_def)
  done

fun option_shape where
  "option_shape adt none some R None = ctor_shape adt none []"
| "option_shape adt none some R (Some x) = ctor_shape adt some [shape_of R x]"

definition rel_option where
  "rel_option adt none some R s F v x \<longleftrightarrow> option_shape adt none some R x s F v"

lemma wf_rel_option: "wf_rel R \<Longrightarrow> wf_rel (rel_option adt none some R)"
  unfolding wf_rel_shapes[of "rel_option adt none some R"] rel_option_def
  by (intro allI, rename_tac x, case_tac x) (simp_all add: wf_ctor shape_of_wf)

lemma unique_rel_option: "unique_rel R \<Longrightarrow> unique_rel (rel_option adt none some R)"
  unfolding unique_rel_def rel_option_def
  apply (intro allI impI, rename_tac s F G v x y, case_tac x; case_tac y)
  by (auto simp: ctor_shape_def shape_of_def)

end
