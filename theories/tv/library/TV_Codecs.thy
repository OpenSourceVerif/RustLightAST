theory TV_Codecs
  imports TV_Library_Rules
begin

section \<open>Decoding a value without changing its placement\<close>

definition tv_decodes :: "'v obs \<Rightarrow> ('a \<Rightarrow> 'v obs) \<Rightarrow> bool" where
  "tv_decodes D R \<longleftrightarrow> (\<forall>s F v. D s F v \<longrightarrow> (\<exists>x. R x s F v))"

lemma tv_decodeD [tv_representation_rules]:
  "tv_decodes D R \<Longrightarrow> D s F v \<Longrightarrow> \<exists>x. R x s F v"
  unfolding tv_decodes_def by blast

lemma tv_decode_map [tv_representation_rules]:
  assumes "tv_decodes D R" "\<And>x s F v. R x s F v \<Longrightarrow> Q (f x) s F v"
  shows "tv_decodes D Q"
  using assms unfolding tv_decodes_def by blast

lemma tv_decode_bool [tv_representation_rules]:
  "tv_decodes p4_bool (\<lambda>x. p4_exact (VBool x))"
  by (auto simp: tv_decodes_def p4_bool_def p4_exact_def p4_atom_def)

lemma tv_decode_unit [tv_representation_rules]:
  "tv_decodes (p4_exact VUnit) (\<lambda>_::unit. p4_exact VUnit)"
  by (simp add: tv_decodes_def)

lemma tv_decode_box [tv_representation_rules]:
  "tv_decodes D R \<Longrightarrow> tv_decodes (p4_box D) (\<lambda>x. p4_box (R x))"
  unfolding tv_decodes_def p4_box_def by blast

lemma tv_decode_nil [tv_datatype_rules]:
  "tv_decodes (p4_fields []) (\<lambda>_::unit. p4_fields [])"
  by (simp add: tv_decodes_def)

lemma tv_decode_cons [tv_datatype_rules]:
  assumes "tv_decodes D R" "tv_decodes (p4_fields Ds) (\<lambda>y. p4_fields (Rs y))"
  shows "tv_decodes (p4_fields (D#Ds)) (\<lambda>z. p4_fields (R (fst z)#Rs (snd z)))"
proof (unfold tv_decodes_def, intro allI impI)
  fix s F vs assume "p4_fields (D#Ds) s F vs"
  then obtain v ws L H where head: "D s L v" and tail: "p4_fields Ds s H ws"
    and frame: "vs = v#ws" "separated L H" "F = L \<union> H" by auto
  obtain x where x: "R x s L v" using tv_decodeD[OF assms(1) head] by blast
  obtain y where y: "p4_fields (Rs y) s H ws" using tv_decodeD[OF assms(2) tail] by blast
  show "\<exists>z. p4_fields (R (fst z) # Rs (snd z)) s F vs"
    using frame x y by (intro exI[of _ "(x,y)"]) auto
qed

lemma tv_decode_pair [tv_datatype_rules]:
  assumes "tv_decodes D R" "tv_decodes E S"
  shows "tv_decodes (p4_tuple [D,E]) (\<lambda>z. p4_tuple [R (fst z),S (snd z)])"
proof -
  have "tv_decodes (p4_fields [E]) (\<lambda>y. p4_fields [S y])"
    using assms(2) unfolding tv_decodes_def by fastforce
  from tv_decode_cons[OF assms(1) this] show ?thesis
    unfolding tv_decodes_def p4_tuple_def by blast
qed

lemma tv_decode_ctor [tv_datatype_rules]:
  "tv_decodes (p4_fields ds) (\<lambda>x. p4_fields (fs x)) \<Longrightarrow>
   tv_decodes (p4_ctor ge p c ds) (\<lambda>x. p4_ctor ge p c (fs x))"
  unfolding tv_decodes_def p4_ctor_def by blast

text \<open>The predicate for one constructor packs its own witness. An
  existential field must be supplied before the constructor guard is used.\<close>
lemma tv_decode_guard [tv_datatype_rules]:
  assumes "tv_decodes D R"
  shows "tv_decodes D (\<lambda>z. p4_exists (\<lambda>x. p4_guard (z = f x) (R x)))"
  using assms unfolding tv_decodes_def p4_exists_def p4_guard_def by blast

lemma tv_decode_alt [tv_datatype_rules]:
  "tv_decodes D R \<Longrightarrow> tv_decodes E S \<Longrightarrow>
    tv_decodes (p4_alt D E) (\<lambda>x. p4_alt (R x) (S x))"
  unfolding tv_decodes_def p4_alt_def by blast

lemma tv_fields_length [tv_datatype_rules]:
  "p4_fields ds s F vs \<Longrightarrow> length vs = length ds"
  by (induction ds arbitrary: F vs) auto

lemma tv_ctor_disjoint [tv_datatype_rules]:
  "p4_ctor ge p c ds s F v \<Longrightarrow> p4_ctor ge q d es s G v \<Longrightarrow>
   p4_path ge p = p4_path ge q \<and> p4_symbol ge c = p4_symbol ge d \<and> length ds = length es"
  unfolding p4_ctor_def by (auto; metis tv_fields_length)

section \<open>Argument decoding preserves the whole resource witness\<close>

definition tv_decodes_args :: "p4_args \<Rightarrow> ('a \<Rightarrow> p4_args) \<Rightarrow> bool" where
  "tv_decodes_args ds ins \<longleftrightarrow>
    (\<forall>s vs W. p4_arguments ds s vs W \<longrightarrow> (\<exists>x. p4_arguments (ins x) s vs W))"

lemma tv_decode_arg [tv_representation_rules]:
  "tv_decodes D R \<Longrightarrow> p4_arg b D s v W \<Longrightarrow> \<exists>x. p4_arg b (R x) s v W"
  by (cases b; unfold p4_arg_def tv_decodes_def; simp only: if_True if_False; blast)

lemma tv_decode_args_nil [tv_representation_rules]:
  "tv_decodes_args [] (\<lambda>_::unit. [])" by (simp add: tv_decodes_args_def)

lemma tv_decode_args_one [tv_representation_rules]:
  "tv_decodes D R \<Longrightarrow> tv_decodes_args [(b,D)] (\<lambda>x. [(b,R x)])"
  unfolding tv_decodes_args_def by (fastforce dest: tv_decode_arg)

lemma tv_decode_args_cons [tv_representation_rules]:
  assumes "tv_decodes D R" "tv_decodes_args ds rs"
  shows "tv_decodes_args ((b,D)#ds) (\<lambda>z. (b,R (fst z)) # rs (snd z))"
proof (unfold tv_decodes_args_def, intro allI impI)
  fix s vs W assume "p4_arguments ((b,D)#ds) s vs W"
  then obtain v ws L H where head: "p4_arg b D s v L" and tail: "p4_arguments ds s ws H"
    and frame: "vs = v#ws" "compatible L H" "W = join_resources L H" by auto
  obtain x where x: "p4_arg b (R x) s v L" using tv_decode_arg[OF assms(1) head] by blast
  obtain y where y: "p4_arguments (rs y) s ws H" using assms(2) tail unfolding tv_decodes_args_def by blast
  show "\<exists>z. p4_arguments ((b,R (fst z)) # rs (snd z)) s vs W"
    using frame x y by (intro exI[of _ "(x,y)"]) auto
qed

lemma tv_decode_calls [tv_representation_rules]:
  "tv_decodes_args ds ins \<Longrightarrow> p4_calls ds vs s \<Longrightarrow> \<exists>x. p4_calls (ins x) vs s"
  unfolding tv_decodes_args_def p4_calls_def by blast

end
