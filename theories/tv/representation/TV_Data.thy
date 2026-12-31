theory TV_Data
  imports TV_Place_Rel
begin

section \<open>Assertions on a value for a fixed HOL object\<close>

type_synonym 'v obs = "memory \<Rightarrow> footprint \<Rightarrow> 'v \<Rightarrow> bool"
type_synonym shape = "rval obs"

abbreviation reads_at where "reads_at m p x \<equiv> observes m p = ResVal x"

definition sound_shape :: "('v \<Rightarrow> bool) \<Rightarrow> 'v obs \<Rightarrow> bool" where
  "sound_shape ok P \<longleftrightarrow> (\<forall>m F v. P m F v \<longrightarrow> ok v \<and> finite F \<and> valid_footprint m F \<and>
     (\<forall>t. mem_extends m t \<longrightarrow> agrees_on F m t \<longrightarrow> P t F v))"

abbreviation wf where "wf P \<equiv> sound_shape intact P"
abbreviation wf_fields where "wf_fields P \<equiv> sound_shape (list_all intact) P"

lemma wf_rel_shapes:
  "wf_rel R \<longleftrightarrow> (\<forall>x. wf (\<lambda>s F v. R s F v x))"
  unfolding wf_rel_def sound_shape_def by blast

lemma agrees_empty[simp]: "agrees_on {} m t" by (simp add: agrees_on_def)
lemma agrees_insert[simp]:
  "agrees_on (insert p F) m t \<longleftrightarrow> observes t p = observes m p \<and> shared_root t p = shared_root m p \<and> agrees_on F m t"
  by (auto simp: agrees_on_def)
lemma agrees_union[simp]:
  "agrees_on (F \<union> G) m t \<longleftrightarrow> agrees_on F m t \<and> agrees_on G m t"
  by (auto simp: agrees_on_def)
lemma valid_simps[simp]:
  "valid_footprint m {}"
  "valid_footprint m (insert p F) \<longleftrightarrow> (\<exists>v. reads_at m p v) \<and> valid_footprint m F"
  by (auto simp: valid_footprint_def)

section \<open>Fields with different HOL types, in declaration order\<close>

definition shape_of :: "'a value_rel \<Rightarrow> 'a \<Rightarrow> shape" where
  "shape_of R a m F v \<longleftrightarrow> R m F v a"
lemma shape_of_wf: "wf_rel R \<Longrightarrow> wf (shape_of R a)"
  by (simp add: wf_rel_shapes shape_of_def[abs_def])
abbreviation bit_shape where "bit_shape \<equiv> shape_of rel_bool"

definition boxed :: "shape \<Rightarrow> shape" where
  "boxed P = shape_of (rel_box (\<lambda>s F v (_::unit). P s F v)) ()"

lemma boxed_iff:
  "boxed P s F v \<longleftrightarrow> (\<exists>h x G. v = VBox h \<and> F = insert (heap_root h) G \<and>
     strong_count s h = 0 \<and> reads_at s (heap_root h) x \<and> P s G x)"
  unfolding boxed_def shape_of_def box_iff by simp

fun fields_of :: "shape list \<Rightarrow> rval list obs" where
  "fields_of [] m F vs \<longleftrightarrow> F = {} \<and> vs = []"
| "fields_of (P # Ps) m F vs \<longleftrightarrow> (\<exists>x xs G H. vs = x # xs \<and> P m G x \<and>
        fields_of Ps m H xs \<and> F = G \<union> H)"

definition ctor_shape :: "path_id \<Rightarrow> sym_id \<Rightarrow> shape list \<Rightarrow> shape" where
  "ctor_shape path tag Ps m F v \<longleftrightarrow>
   (\<exists>vs. v = VCtor path tag vs \<and> fields_of Ps m F vs)"

lemma wf_bit: "wf (bit_shape b)" by (rule shape_of_wf[OF wf_scalars(2)])
lemma wf_box: "wf P \<Longrightarrow> wf (boxed P)"
  unfolding boxed_def by (rule shape_of_wf, rule wf_rel_pointer) (simp add: wf_rel_shapes)

lemma wf_use:
  assumes "sound_shape ok P" "P m F x"
  shows "ok x" "finite F" "valid_footprint m F"
    "\<And>t. mem_extends m t \<Longrightarrow> agrees_on F m t \<Longrightarrow> P t F x"
proof -
  have A: "ok x \<and> finite F \<and> valid_footprint m F \<and>
     (\<forall>t. mem_extends m t \<longrightarrow> agrees_on F m t \<longrightarrow> P t F x)"
    by (rule mp[OF spec[OF spec[OF spec[OF assms(1)[unfolded sound_shape_def]]]] assms(2)])
  from A show "ok x" "finite F" "valid_footprint m F" by simp_all
  from A show "\<And>t. mem_extends m t \<Longrightarrow> agrees_on F m t \<Longrightarrow> P t F x" by simp
qed

lemma wf_seq: "list_all (sound_shape intact) Ps \<Longrightarrow> wf_fields (fields_of Ps)"
proof (induction Ps)
  case Nil then show ?case by (simp add: sound_shape_def)
next
  case (Cons P Ps)
  have a: "wf P" and b: "wf_fields (fields_of Ps)" using Cons by simp_all
  show ?case
  proof (unfold sound_shape_def, intro allI impI)
    fix m F vs assume "fields_of (P # Ps) m F vs"
    then obtain x xs G H where e: "vs = x # xs" and L: "P m G x"
      and R: "fields_of Ps m H xs" and f: "F = G \<union> H" by auto
    show "list_all intact vs \<and> finite F \<and> valid_footprint m F \<and>
      (\<forall>t. mem_extends m t \<longrightarrow> agrees_on F m t \<longrightarrow> fields_of (P # Ps) t F vs)"
      apply (simp only: e f list_all_simps finite_Un valid_simps valid_footprint_union wf_use(1-3)[OF a L] wf_use(1-3)[OF b R]
         simp_thms agrees_union)
      apply (intro allI impI)
      apply (subst fields_of.simps)
      apply (rule exI[of _ x], rule exI[of _ xs], rule exI[of _ G], rule exI[of _ H])
      using wf_use(4)[OF a L] wf_use(4)[OF b R] by auto
  qed
qed

lemma intact_ctor: "intact (VCtor path tag vs) = list_all intact vs"
  by (induction vs) simp_all
lemma wf_ctor: "list_all (sound_shape intact) Ps \<Longrightarrow> wf (ctor_shape path tag Ps)"
proof -
  assume h: "list_all (sound_shape intact) Ps"
  show ?thesis
  proof (unfold sound_shape_def, intro allI impI)
    fix m F v assume "ctor_shape path tag Ps m F v"
    then obtain vs where v: "v = VCtor path tag vs" and g: "fields_of Ps m F vs"
      unfolding ctor_shape_def by blast
    note x = wf_use[OF wf_seq[OF h] g]
    show "intact v \<and> finite F \<and> valid_footprint m F \<and> (\<forall>t. mem_extends m t \<longrightarrow> agrees_on F m t \<longrightarrow> ctor_shape path tag Ps t F v)"
      using x by (simp add: v ctor_shape_def intact_ctor del: intact.simps)
  qed
qed

section \<open>Uniqueness of the mathematical object\<close>

definition common :: "'v obs \<Rightarrow> 'v obs \<Rightarrow> bool" where
  "common P Q \<longleftrightarrow> (\<exists>m F G v. P m F v \<and> Q m G v)"

lemma common_box: "common (boxed P) (boxed Q) \<Longrightarrow> common P Q"
  by (fastforce simp: common_def boxed_iff)
lemma common_ctor:
  "common (ctor_shape a b Ps) (ctor_shape c d Qs) \<Longrightarrow> common (fields_of Ps) (fields_of Qs)"
  by (fastforce simp: common_def ctor_shape_def)
lemma common_head:
  "common (fields_of (P # Ps)) (fields_of (Q # Qs)) \<Longrightarrow> common P Q \<and> common (fields_of Ps) (fields_of Qs)"
  by (fastforce simp: common_def)
lemma common_nil[simp]:
  "\<not> common (fields_of []) (fields_of (P # Ps))"
  "\<not> common (fields_of (P # Ps)) (fields_of [])"
  by (simp_all add: common_def)
lemma common_bit: "common (bit_shape a) (bit_shape b) \<Longrightarrow> a = b"
  by (auto simp: common_def shape_of_def rel_scalar_def)

definition tuple_shape :: "shape list \<Rightarrow> shape" where
  "tuple_shape Ps m F v \<longleftrightarrow> (\<exists>vs. v = VTuple vs \<and> fields_of Ps m F vs)"

definition struct_shape :: "path_id \<Rightarrow> sym_id list \<Rightarrow> shape list \<Rightarrow> shape" where
  "struct_shape path ns Ps m F v \<longleftrightarrow> distinct ns \<and> (\<exists>fs. v = VStruct path fs \<and>
     map fst fs = ns \<and> fields_of Ps m F (map snd fs))"

lemma intact_fields:
  "intact (VStruct path fs) = list_all intact (map snd fs)"
  "intact (VTuple vs) = list_all intact vs"
  subgoal by (induction fs) (auto split: prod.splits)
  subgoal by (induction vs) simp_all
  done

lemma wf_tuple:
  assumes ps: "list_all wf Ps"
  shows "wf (tuple_shape Ps)"
proof (unfold sound_shape_def, intro allI impI)
  fix s F v assume "tuple_shape Ps s F v"
  then obtain vs where eq: "v = VTuple vs" and fields: "fields_of Ps s F vs"
    unfolding tuple_shape_def by blast
  show "intact v \<and> finite F \<and> valid_footprint s F \<and>
      (\<forall>t. mem_extends s t \<longrightarrow> agrees_on F s t \<longrightarrow> tuple_shape Ps t F v)"
    using wf_use[OF wf_seq[OF ps] fields]
    by (simp add: eq tuple_shape_def intact_fields del: intact.simps)
qed

lemma wf_struct:
  assumes ps: "list_all wf Ps"
  shows "wf (struct_shape path ns Ps)"
proof (unfold sound_shape_def, intro allI impI)
  fix s F v assume "struct_shape path ns Ps s F v"
  then obtain fs where eq: "v = VStruct path fs" "distinct ns" "map fst fs = ns"
    and fields: "fields_of Ps s F (map snd fs)" unfolding struct_shape_def by blast
  show "intact v \<and> finite F \<and> valid_footprint s F \<and>
      (\<forall>t. mem_extends s t \<longrightarrow> agrees_on F s t \<longrightarrow> struct_shape path ns Ps t F v)"
    using wf_use[OF wf_seq[OF ps] fields]
    by (simp add: eq struct_shape_def intact_fields del: intact.simps)
qed

named_theorems tv_shape "well-formedness of data representations"
lemmas [tv_shape] = wf_bit wf_box wf_ctor wf_struct wf_tuple shape_of_wf
method_setup tv_shape = \<open>
  Scan.succeed (fn ctxt =>
    let val rules = Named_Theorems.get ctxt @{named_theorems tv_shape}
    in SIMPLE_METHOD (ALLGOALS (asm_full_simp_tac (ctxt addsimps rules))) end)
\<close>

end
