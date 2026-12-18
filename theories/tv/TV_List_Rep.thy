theory TV_List_Rep
  imports TV_Place_Rel
begin

section \<open>A polymorphic enum with a boxed recursive field\<close>

text \<open>The recursion is on the HOL list. Neither a heap traversal bound
  nor a runtime list value constructor is needed.\<close>

primrec list_shape ::
  "path_id \<Rightarrow> sym_id \<Rightarrow> sym_id \<Rightarrow> 'a value_rel \<Rightarrow> 'a list \<Rightarrow> memory \<Rightarrow> footprint \<Rightarrow> rval \<Rightarrow> bool"
where
  "list_shape adt nil cons R [] s F v \<longleftrightarrow> F = {} \<and> v = VCtor adt nil []"
| "list_shape adt nil cons R (x # xs) s F v \<longleftrightarrow>
    (\<exists>w h tail I J. v = VCtor adt cons [w, VBox h] \<and>
      F = insert (Place (HeapCell h) []) (I \<union> J) \<and>
      R s I w x \<and> \<not> shared_root s (heap_root h) \<and> observes s (Place (HeapCell h) []) = ResVal tail \<and>
      list_shape adt nil cons R xs s J tail)"

definition rel_list :: "path_id \<Rightarrow> sym_id \<Rightarrow> sym_id \<Rightarrow> 'a value_rel \<Rightarrow> 'a list value_rel" where
  "rel_list adt nil cons R s F v xs \<longleftrightarrow> list_shape adt nil cons R xs s F v"

lemma list_shape_facts:
  assumes wf: "wf_rel R" and rep: "list_shape adt nil cons R xs s F v"
  shows "intact v \<and> finite F \<and> valid_footprint s F"
  using rep
proof (induction xs arbitrary: F v)
  case Nil
  then show ?case by (simp add: valid_footprint_def)
next
  case (Cons x xs)
  then obtain w h tail I J where e: "v = VCtor adt cons [w,VBox h]"
    "F = insert (Place (HeapCell h) []) (I \<union> J)" "R s I w x"
    "observes s (Place (HeapCell h) []) = ResVal tail"
    "list_shape adt nil cons R xs s J tail" "\<not> shared_root s (heap_root h)" by auto
  show ?case using e wf_rel_facts[OF wf e(3)] Cons.IH[OF e(5)]
    unfolding valid_footprint_def by auto
qed

lemma list_shape_frame:
  assumes wf: "wf_rel R" and ext: "mem_extends s t"
    and rep: "list_shape adt nil cons R xs s F v" and same: "agrees_on F s t"
  shows "list_shape adt nil cons R xs t F v"
  using rep same
proof (induction xs arbitrary: F v)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then obtain w h tail I J where e: "v = VCtor adt cons [w,VBox h]"
    "F = insert (Place (HeapCell h) []) (I \<union> J)" "R s I w x"
    "observes s (Place (HeapCell h) []) = ResVal tail"
    "list_shape adt nil cons R xs s J tail" "\<not> shared_root s (heap_root h)" by auto
  have head: "R t I w x" using wf_frame[OF wf e(3) _ ext] Cons.prems(2) e(2)
    by (blast intro: agrees_on_subset)
  have rest: "list_shape adt nil cons R xs t J tail" using Cons.IH[OF e(5)] Cons.prems(2) e(2)
    by (blast intro: agrees_on_subset)
  have ptr: "observes t (Place (HeapCell h) []) = ResVal tail"
    using Cons.prems(2) e(2,4) unfolding agrees_on_def by auto
  have box: "\<not> shared_root t (heap_root h)" using Cons.prems(2) e(2,6) unfolding agrees_on_def by auto
  show ?case using head rest ptr box by (simp only: list_shape.simps e(1,2)) blast
qed

theorem wf_rel_list:
  assumes wf: "wf_rel R"
  shows "wf_rel (rel_list adt nil cons R)"
proof (unfold wf_rel_def rel_list_def, intro allI impI)
  fix s F v xs assume a: "list_shape adt nil cons R xs s F v"
  show "intact v \<and> finite F \<and> valid_footprint s F \<and>
    (\<forall>t. agrees_on F s t \<longrightarrow> mem_extends s t \<longrightarrow> list_shape adt nil cons R xs t F v)"
    using list_shape_facts[OF wf a] list_shape_frame[OF wf _ a] by blast
qed

lemma unique_rel_list:
  assumes uniq: "unique_rel R"
  shows "unique_rel (rel_list adt nil cons R)"
proof (unfold unique_rel_def rel_list_def, intro allI impI)
  fix s F G v xs ys
  assume x: "list_shape adt nil cons R xs s F v"
    and y: "list_shape adt nil cons R ys s G v"
  from x y show "xs = ys"
  proof (induction xs arbitrary: F G v ys)
    case Nil
    then show ?case by (cases ys) auto
  next
    case (Cons x xs)
    obtain w h tail I J where v: "v = VCtor adt cons [w,VBox h]"
      and hx: "R s I w x" and read: "observes s (Place (HeapCell h) []) = ResVal tail"
      and tx: "list_shape adt nil cons R xs s J tail" using Cons.prems(1) by auto
    obtain y zs K L where eq: "ys = y # zs" and hy: "R s K w y"
      and ty: "list_shape adt nil cons R zs s L tail"
      using Cons.prems(2) by (cases ys) (auto simp: v read)
    have "x = y" using uniq hx hy unfolding unique_rel_def by blast
    with Cons.IH[OF tx ty] eq show ?case by simp
  qed
qed

section \<open>Shared reads and exclusive roots\<close>

lemma shared_pair:
  assumes read: "observes s p = ResVal (VBool b)"
  shows "rel_pair (rel_ref Shared (rel_scalar VBool)) (rel_ref Shared (rel_scalar VBool))
    s {p} (VTuple [VRef Shared p,VRef Shared p]) (b,b)"
  unfolding rel_pair_def
  apply (rule exI[of _ "{p}"], rule exI[of _ "{p}"])
  by (simp add: rel_pointer_def read)

lemma exclusive_roots_distinct:
  "separated {Place (HeapCell i) []} {Place (HeapCell j) []} \<longleftrightarrow> i \<noteq> j"
  by (auto simp: separated_def)

lemma parent_child_not_separate: "\<not> separated {p} {subplace p f}"
  by (simp add: separated_def)

end
