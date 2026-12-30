theory TV_Resources
  imports TV_Data
begin

section \<open>A separate account of exclusive and shared dependencies\<close>

record resources =
  owned :: footprint
  borrowed_mut :: footprint
  shared :: footprint

definition exclusive where "exclusive W = owned W \<union> borrowed_mut W"
definition dependencies where "dependencies W = exclusive W \<union> shared W"

definition compatible where
  "compatible W Z \<longleftrightarrow> separated (exclusive W) (dependencies Z) \<and>
                       separated (exclusive Z) (dependencies W)"

definition resource_ok where
  "resource_ok s W \<longleftrightarrow> finite (dependencies W) \<and> valid_footprint s (dependencies W) \<and>
     separated (owned W) (borrowed_mut W) \<and> separated (exclusive W) (shared W)"

definition join_resources where
  "join_resources W Z = \<lparr>owned = owned W \<union> owned Z,
    borrowed_mut = borrowed_mut W \<union> borrowed_mut Z, shared = shared W \<union> shared Z\<rparr>"

lemma overlap_sym: "overlaps p q \<Longrightarrow> overlaps q p"
  by (cases p; cases q) auto
lemma separated_sym: "separated F G \<Longrightarrow> separated G F"
  unfolding separated_def by (blast intro: overlap_sym)
lemma dependencies_join:
  "dependencies (join_resources W Z) = dependencies W \<union> dependencies Z"
  by (auto simp: dependencies_def exclusive_def join_resources_def)
lemma resource_join:
  assumes "resource_ok s W" "resource_ok s Z" "compatible W Z"
  shows "resource_ok s (join_resources W Z)"
  using assms unfolding resource_ok_def dependencies_join finite_Un valid_footprint_union
    compatible_def
  by (auto simp: join_resources_def exclusive_def dependencies_def separated_def; blast intro: overlap_sym)

type_synonym 'a resource_rel = "memory \<Rightarrow> resources \<Rightarrow> rval \<Rightarrow> 'a \<Rightarrow> bool"

definition represented where
  "represented R A s W v a \<longleftrightarrow> R s (dependencies W) v a \<and> A s W v a \<and> resource_ok s W"

definition resource_pair :: "'a resource_rel \<Rightarrow> 'b resource_rel \<Rightarrow> ('a \<times> 'b) resource_rel" where
  "resource_pair A B s W v z \<longleftrightarrow> (\<exists>L H x y. v = VTuple [x,y] \<and> W = join_resources L H \<and>
    compatible L H \<and> A s L x (fst z) \<and> B s H y (snd z))"

lemma represented_pair:
  assumes l: "represented R A s L x a" and r: "represented T B s H y b"
    and c: "compatible L H"
  shows "represented (rel_pair R T) (resource_pair A B) s (join_resources L H)
           (VTuple [x,y]) (a,b)"
  using assms unfolding represented_def rel_pair_def resource_pair_def dependencies_join
  by (simp only: fst_conv snd_conv) (blast intro: resource_join)

abbreviation shared_places where
  "shared_places F \<equiv> \<lparr>owned = {}, borrowed_mut = {}, shared = F\<rparr>"
abbreviation mut_places where
  "mut_places F \<equiv> \<lparr>owned = {}, borrowed_mut = F, shared = {}\<rparr>"
abbreviation own_places where
  "own_places F \<equiv> \<lparr>owned = F, borrowed_mut = {}, shared = {}\<rparr>"

lemma sharing_is_allowed: "compatible (shared_places F) (shared_places F)"
  by (simp add: compatible_def exclusive_def separated_def)
lemma overlapping_loan_rejected:
  "\<not> compatible (mut_places {p}) (shared_places {subplace p f})"
  "\<not> compatible (own_places {p}) (mut_places {p})"
  by (simp_all add: compatible_def dependencies_def exclusive_def separated_def)
lemma sibling_loans:
  "a \<noteq> b \<Longrightarrow> compatible (mut_places {subplace p a}) (mut_places {subplace p b})"
  by (cases p) (auto simp: compatible_def dependencies_def exclusive_def separated_def)

section \<open>Parameterised resource interpretation of the boxed list\<close>

text \<open>A payload relation assigns its own resources. Each cons adds an
  exclusive root for the tail; neither its head nor its tail may alias that
  root exclusively or for a shared read.\<close>

primrec list_resources ::
  "path_id \<Rightarrow> sym_id \<Rightarrow> sym_id \<Rightarrow> 'a resource_rel \<Rightarrow> 'a list \<Rightarrow> memory \<Rightarrow> resources \<Rightarrow> rval \<Rightarrow> bool"
where
  "list_resources adt n c A [] s W v \<longleftrightarrow> W = own_places {} \<and> v = VCtor adt n []"
| "list_resources adt n c A (x#xs) s W v \<longleftrightarrow> (\<exists>y h tail L H.
     v = VCtor adt c [y,VBox h] \<and> A s L y x \<and>
     observes s (heap_root h) = ResVal tail \<and> list_resources adt n c A xs s H tail \<and>
     compatible L H \<and> compatible (own_places {heap_root h}) (join_resources L H) \<and>
     W = join_resources (own_places {heap_root h}) (join_resources L H))"

definition resource_list where
  "resource_list adt n c A s W v xs \<longleftrightarrow> list_resources adt n c A xs s W v"

lemma list_resources_ok:
  assumes payload: "\<And>W v x. A s W v x \<Longrightarrow> resource_ok s W"
    and rep: "list_resources adt n c A xs s W v"
  shows "resource_ok s W"
  using rep
proof (induction xs arbitrary: W v)
  case Nil then show ?case
    by (simp add: resource_ok_def dependencies_def exclusive_def separated_def)
next
  case (Cons x xs)
  then obtain y h tail L H where facts: "A s L y x" "observes s (heap_root h) = ResVal tail"
    "list_resources adt n c A xs s H tail" "compatible L H"
    "compatible (own_places {heap_root h}) (join_resources L H)"
    "W = join_resources (own_places {heap_root h}) (join_resources L H)" by auto
  have root: "resource_ok s (own_places {heap_root h})"
    by (simp add: resource_ok_def dependencies_def exclusive_def separated_def facts(2))
  show ?case unfolding facts(6) by (rule resource_join[OF root
     resource_join[OF payload[OF facts(1)] Cons.IH[OF facts(3)] facts(4)] facts(5)])
qed

end
