theory TV_Tree_Test
  imports "RustLight_TV.TV_Data"
begin

section \<open>FlagTree. Source datatypes reproduced from IntegratedTree_Test.thy, lines 5–10.\<close>

datatype (plugins del: quickcheck_full_exhaustive quickcheck_narrowing) flag_pair =
  Flags bool bool

datatype (plugins del: quickcheck_full_exhaustive quickcheck_narrowing) flag_tree =
    FTLeaf flag_pair
  | FTNode flag_tree flag_pair flag_tree

locale flag_layout =
  fixes pair_id tree_id :: path_id
    and flags_tag leaf_tag node_tag :: sym_id
begin

primrec pair_shape :: "flag_pair \<Rightarrow> shape" where
  "pair_shape (Flags b c) = ctor_shape pair_id flags_tag [bit_shape b, bit_shape c]"

primrec tree_shape :: "flag_tree \<Rightarrow> shape" where
  "tree_shape (FTLeaf a) = ctor_shape tree_id leaf_tag [pair_shape a]"
| "tree_shape (FTNode l a r) =
     ctor_shape tree_id node_tag [boxed (tree_shape l), pair_shape a, boxed (tree_shape r)]"

lemma wf_pair[tv_shape]: "wf (pair_shape a)"
  by (cases a) (simp add: wf_ctor wf_bit)
lemma wf_tree: "wf (tree_shape a)"
  by (induction a) tv_shape

definition rel_tree where
  "rel_tree m F v a \<longleftrightarrow> tree_shape a m F v"

theorem tree_frame:
  "rel_tree m F v a \<Longrightarrow> mem_extends m t \<Longrightarrow> agrees_on F m t \<Longrightarrow> rel_tree t F v a"
  unfolding rel_tree_def by (rule wf_use(4)[OF wf_tree])

lemma common_pair: "common (pair_shape a) (pair_shape b) \<Longrightarrow> a = b"
  by (cases a; cases b; auto dest!: common_ctor common_head common_bit)

lemma common_tree: "common (tree_shape a) (tree_shape b) \<Longrightarrow> a = b"
proof (induction a arbitrary: b)
  case (FTLeaf a)
  then show ?case by (cases b; auto dest!: common_ctor common_head common_pair)
next
  case (FTNode l x r)
  then show ?case by (cases b; auto dest!: common_ctor common_head common_box common_pair)
qed

theorem tree_unique: "rel_tree m F v a \<Longrightarrow> rel_tree m G v b \<Longrightarrow> a = b"
  by (rule common_tree) (unfold common_def rel_tree_def, blast)

lemma wf_rel_tree: "wf_rel rel_tree"
  by (simp add: wf_rel_shapes rel_tree_def[abs_def] wf_tree)
lemma unique_rel_tree: "unique_rel rel_tree"
  unfolding unique_rel_def by (blast intro: tree_unique)
theorem tree_at_frame:
  "rel_at rel_tree s F p a \<Longrightarrow> agrees_on F s t \<Longrightarrow> mem_extends s t \<Longrightarrow> rel_at rel_tree t F p a"
  by (rule rel_at_frame[OF wf_rel_tree])

text \<open>A semantic test on raw RustLight values. Observation can hold despite duplicate Box handles.\<close>
abbreviation payload where
  "payload b c \<equiv> VCtor pair_id flags_tag [VBool b, VBool c]"
abbreviation one_cell where
  "one_cell b c \<equiv> empty_memory\<lparr>heap_cells := [BoxValue (VCtor tree_id leaf_tag [payload b c])]\<rparr>"
lemma repeated_box:
  "rel_tree (one_cell b c) {Place (HeapCell 0) []}
      (VCtor tree_id node_tag [VBox 0, payload d e, VBox 0])
      (FTNode (FTLeaf (Flags b c)) (Flags d e) (FTLeaf (Flags b c)))"
  by (simp add: rel_tree_def ctor_shape_def boxed_iff shape_of_def rel_scalar_def
    observes_heap_root strong_count_def)

section \<open>Separate ownership condition for the Box-only recursive type\<close>

definition owner_edge :: "shape \<Rightarrow> shape" where
  "owner_edge P m W v \<longleftrightarrow> (\<exists>h x G. v = VBox h \<and>
      reads_at m (Place (HeapCell h) []) x \<and> P m G x \<and>
      Place (HeapCell h) [] \<notin> G \<and> W = insert (Place (HeapCell h) []) G)"

text \<open>The scalar payload owns nothing. The value relation checks its contents.\<close>
primrec resources :: "flag_tree \<Rightarrow> shape" where
  "resources (FTLeaf a) = (\<lambda>m W v. W = {})"
| "resources (FTNode l a r) = (\<lambda>m W v.
    \<exists>x y z L R. v = VCtor tree_id node_tag [x,y,z] \<and>
      owner_edge (resources l) m L x \<and> owner_edge (resources r) m R z \<and>
      L \<inter> R = {} \<and> W = L \<union> R)"

definition owned_tree where
  "owned_tree m F W v a \<longleftrightarrow> rel_tree m F v a \<and> resources a m W v"

lemma owned_siblings:
  assumes "owned_tree m F W (VCtor tree_id node_tag [VBox i, y, VBox j]) (FTNode l a r)"
  shows "i \<noteq> j"
proof -
  from assms obtain L R where L: "owner_edge (resources l) m L (VBox i)"
    and R: "owner_edge (resources r) m R (VBox j)" and d: "L \<inter> R = {}"
    by (auto simp: owned_tree_def)
  have "Place (HeapCell i) [] \<in> L" using L unfolding owner_edge_def by auto
  moreover have "Place (HeapCell j) [] \<in> R" using R unfolding owner_edge_def by auto
  ultimately show ?thesis using d by auto
qed

abbreviation two_cells where
  "two_cells b c \<equiv> empty_memory\<lparr>heap_cells := [BoxValue (VCtor tree_id leaf_tag [payload b c]),
      BoxValue (VCtor tree_id leaf_tag [payload b c])]\<rparr>"
lemma equal_children_distinct_boxes:
  "owned_tree (two_cells b c) {Place (HeapCell 0) [], Place (HeapCell 1) []}
      {Place (HeapCell 0) [], Place (HeapCell 1) []}
      (VCtor tree_id node_tag [VBox 0, payload d e, VBox 1])
      (FTNode (FTLeaf (Flags b c)) (Flags d e) (FTLeaf (Flags b c)))"
  by (auto simp: owned_tree_def owner_edge_def rel_tree_def ctor_shape_def boxed_iff
    shape_of_def rel_scalar_def observes_heap_root strong_count_def)

lemma owner_edge_stable:
  assumes keep: "\<And>G z. P m G z \<Longrightarrow> agrees_on G m t \<Longrightarrow> P t G z"
    and edge: "owner_edge P m W v" and ag: "agrees_on W m t"
  shows "owner_edge P t W v"
proof -
  from edge obtain h x G where a: "v = VBox h" "reads_at m (Place (HeapCell h) []) x"
    "P m G x" "Place (HeapCell h) [] \<notin> G" "W = insert (Place (HeapCell h) []) G"
    unfolding owner_edge_def by blast
  have "P t G x" using keep[OF a(3)] ag a(5) by simp
  moreover have "reads_at t (Place (HeapCell h) []) x" using ag a(2,5) by auto
  ultimately show ?thesis using a(1,4,5) unfolding owner_edge_def by blast
qed

lemma resources_stable: "resources a m W v \<Longrightarrow> agrees_on W m t \<Longrightarrow> resources a t W v"
proof (induction a arbitrary: W v)
  case (FTLeaf a) then show ?case by simp
next
  case (FTNode l a r)
  from FTNode.prems(1) obtain x y z L R where h:
    "v = VCtor tree_id node_tag [x,y,z]" "owner_edge (resources l) m L x"
    "owner_edge (resources r) m R z" "L \<inter> R = {}" "W = L \<union> R" by auto
  have ag: "agrees_on L m t" "agrees_on R m t" using FTNode.prems(2) h(5) by simp_all
  show ?case using owner_edge_stable[OF FTNode.IH(1) h(2) ag(1)]
    owner_edge_stable[OF FTNode.IH(2) h(3) ag(2)] h(1,4,5) by (simp, blast)
qed

theorem owned_tree_frame:
  "owned_tree m F W v a \<Longrightarrow> mem_extends m t \<Longrightarrow> agrees_on (F \<union> W) m t \<Longrightarrow> owned_tree t F W v a"
  unfolding owned_tree_def agrees_union by (metis tree_frame resources_stable)

end
end
