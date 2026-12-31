theory TV_Box_Ownership
imports "RustLight_TV.TV_Peano"
begin

section \<open>A compositional law for finite trees of uniquely owned boxes\<close>

definition roots_in where
  "roots_in s F \<longleftrightarrow> F \<subseteq> (\<lambda>i. heap_root i) ` {..<length (heap_cells s)}"

definition appended where
  "appended s t \<longleftrightarrow> stack_slots t = stack_slots s \<and> (\<exists>xs. heap_cells t = heap_cells s @ xs)"

definition cleared where
  "cleared s F t \<longleftrightarrow> (\<forall>j. at_nat (heap_cells t) j =
     (if heap_root j \<in> F then Some HeapDead else at_nat (heap_cells s) j))"

definition box_laws ::
  "'v obs \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'v \<Rightarrow> 'v action) \<Rightarrow> (nat \<Rightarrow> 'v \<Rightarrow> memory \<Rightarrow> memory) \<Rightarrow> bool"
where
  "box_laws P ok cp del \<longleftrightarrow>
    (\<forall>s F v. P s F v \<longrightarrow> ok v \<and> roots_in s F \<and>
      (\<forall>t. (\<forall>i. heap_root i \<in> F \<longrightarrow> at_nat (heap_cells t) i = at_nat (heap_cells s) i) \<longrightarrow> P t F v) \<and>
      (\<exists>t G w. exec (\<lambda>k. cp k v) s w t \<and> P t G w \<and> G \<subseteq> fresh_heap s \<and> appended s t) \<and>
      (\<forall>k. card F \<le> k \<longrightarrow> cleared s F (del k v s)))"

abbreviation exclusive_shape where
  "exclusive_shape P \<equiv> box_laws P intact clone_val release"
abbreviation exclusive_fields where
  "exclusive_fields P \<equiv> box_laws P (list_all intact) (\<lambda>k. list_v (clone_val k)) (\<lambda>k. fold (release k))"

lemma box_facts:
  assumes "box_laws P ok cp del" "P s F v"
  shows "ok v" "roots_in s F"
    "(\<And>i. heap_root i \<in> F \<Longrightarrow> at_nat (heap_cells t) i = at_nat (heap_cells s) i) \<Longrightarrow> P t F v"
    "\<exists>t G w. exec (\<lambda>k. cp k v) s w t \<and> P t G w \<and> G \<subseteq> fresh_heap s \<and> appended s t"
    "card F \<le> k \<Longrightarrow> cleared s F (del k v s)"
  using assms unfolding box_laws_def by blast+

lemma roots_finite: "roots_in s F \<Longrightarrow> finite F"
  unfolding roots_in_def by (erule finite_subset) simp
lemma roots_bound: "roots_in s F \<Longrightarrow> card F \<le> length (heap_cells s)"
  unfolding roots_in_def
  by (drule card_mono[OF finite_imageI[OF finite_lessThan]]) (simp add: card_image inj_on_def)
lemma roots_apart: "roots_in s F \<Longrightarrow> G \<subseteq> fresh_heap s \<Longrightarrow> F \<inter> G = {}"
  proof -
  assume a: "roots_in s F" and b: "G \<subseteq> fresh_heap s"
  show ?thesis
  proof (rule equals0I)
    fix p assume "p \<in> F \<inter> G"
    then have "p \<in> (\<lambda>i. heap_root i) ` {..<length (heap_cells s)}" "p \<in> fresh_heap s"
      using a b unfolding roots_in_def by blast+
    then show False by (auto simp: fresh_heap_def)
  qed
qed
lemma appended_trans: "appended s t \<Longrightarrow> appended t u \<Longrightarrow> appended s u"
  unfolding appended_def by auto
lemma fresh_sub: "appended s t \<Longrightarrow> fresh_heap t \<subseteq> fresh_heap s"
  unfolding appended_def fresh_heap_def by auto
lemma appended_frame:
  assumes law: "box_laws P ok cp del" and p: "P s F v" and a: "appended s t"
  shows "P t F v"
  by (rule box_facts(3)[OF law p])
     (use box_facts(2)[OF law p] a in \<open>auto simp: roots_in_def appended_def nth_append dest: subsetD\<close>)

lemma box_drop:
  "exclusive_shape P \<Longrightarrow> P s F v \<Longrightarrow> cleared s F (drop_value v s)"
  unfolding drop_value_def by (metis box_facts(2,5) roots_bound le_SucI)

definition unique_box :: "shape \<Rightarrow> shape" where
  "unique_box P s F v \<longleftrightarrow> (\<exists>h w G. v = VBox h \<and> F = insert (heap_root h) G \<and>
   at_nat (heap_cells s) h = Some (BoxValue w) \<and> P s G w \<and> heap_root h \<notin> G)"

definition unique_cons :: "shape \<Rightarrow> rval list obs \<Rightarrow> rval list obs" where
  "unique_cons P Q s F vs \<longleftrightarrow> (\<exists>v ws G H. vs = v # ws \<and> F = G \<union> H \<and> G \<inter> H = {} \<and>
     P s G v \<and> Q s H ws)"

primrec unique_fields :: "shape list \<Rightarrow> rval list obs" where
  "unique_fields [] = (\<lambda>s F vs. vs = [] \<and> F = {})"
| "unique_fields (P # Ps) = unique_cons P (unique_fields Ps)"

definition unique_ctor :: "path_id \<Rightarrow> sym_id \<Rightarrow> shape list \<Rightarrow> shape" where
  "unique_ctor p n Ps s F v \<longleftrightarrow> (\<exists>vs. v = VCtor p n vs \<and> unique_fields Ps s F vs)"

lemma bit_exclusive: "exclusive_shape (bit_shape b)"
proof -
  have c: "exec (\<lambda>k. clone_val k (VBool b)) s (VBool b) s" for s
    by (rule exec_shift, simp add: pure_v_def emit_def)
  have d: "release k (VBool b) s = s" for k s by (cases k) simp_all
  show ?thesis unfolding box_laws_def shape_of_def rel_scalar_def
    by (auto simp: roots_in_def cleared_def d; rule exI, rule conjI, rule c, simp add: appended_def)
qed

lemma nil_exclusive: "exclusive_fields (unique_fields [])"
  by (auto simp: box_laws_def roots_in_def cleared_def pure_v_def emit_def appended_def)

lemma box_lawsI:
  assumes "\<And>s F v. P s F v \<Longrightarrow> ok v \<and> roots_in s F \<and>
      (\<forall>t. (\<forall>i. heap_root i \<in> F \<longrightarrow> at_nat (heap_cells t) i = at_nat (heap_cells s) i) \<longrightarrow> P t F v) \<and>
      (\<exists>t G w. exec (\<lambda>k. cp k v) s w t \<and> P t G w \<and> G \<subseteq> fresh_heap s \<and> appended s t) \<and>
      (\<forall>k. card F \<le> k \<longrightarrow> cleared s F (del k v s))"
  shows "box_laws P ok cp del"
  using assms unfolding box_laws_def by blast

lemma exclusive_cons:
  assumes a: "exclusive_shape P" and b: "exclusive_fields Q"
  shows "exclusive_fields (unique_cons P Q)"
proof (rule box_lawsI)
  fix s F vs assume "unique_cons P Q s F vs"
  then obtain v ws G H where eq: "vs = v # ws" "F = G \<union> H" and dis: "G \<inter> H = {}"
    and p: "P s G v" and q: "Q s H ws" unfolding unique_cons_def by blast
  have rb: "roots_in s G" "roots_in s H"
    using box_facts(2)[OF a p] box_facts(2)[OF b q] by auto
  have fr: "unique_cons P Q t F vs"
    if keep: "\<forall>i. heap_root i \<in> F \<longrightarrow> at_nat (heap_cells t) i = at_nat (heap_cells s) i" for t
  proof -
    have "P t G v" by (rule box_facts(3)[OF a p]) (use keep eq in auto)
    moreover have "Q t H ws" by (rule box_facts(3)[OF b q]) (use keep eq in auto)
    ultimately show ?thesis unfolding unique_cons_def using eq dis by blast
  qed
  obtain t G' v' where c: "exec (\<lambda>k. clone_val k v) s v' t" "P t G' v'"
     "G' \<subseteq> fresh_heap s" "appended s t" using box_facts(4)[OF a p] by blast
  obtain u H' ws' where d: "exec (\<lambda>k. list_v (clone_val k) ws) t ws' u" "Q u H' ws'"
     "H' \<subseteq> fresh_heap t" "appended t u"
    using box_facts(4)[OF b appended_frame[OF b q c(4)]] by blast
  have cp: "exec (\<lambda>k. list_v (clone_val k) vs) s (v' # ws') u"
    unfolding eq by (rule exec_list_cons[where f=clone_val, OF c(1) d(1)])
  have out: "unique_cons P Q u (G' \<union> H') (v' # ws')"
    using roots_apart[OF box_facts(2)[OF a c(2)] d(3)] appended_frame[OF a c(2) d(4)] d(2)
    unfolding unique_cons_def by blast
  have fresh: "G' \<union> H' \<subseteq> fresh_heap s" using c(3) fresh_sub[OF c(4)] d(3) by blast
  have del: "cleared s F (fold (release k) vs s)" if fuel: "card F \<le> k" for k
  proof -
    have l: "card G \<le> k" "card H \<le> k" using fuel eq(2)
      card_Un_disjoint[OF roots_finite[OF rb(1)] roots_finite[OF rb(2)] dis] by auto
    have dl: "cleared s G (release k v s)" by (rule box_facts(5)[OF a p l(1)])
    have qt: "Q (release k v s) H ws"
      by (rule box_facts(3)[OF b q]) (use dl dis in \<open>auto simp only: cleared_def, fastforce\<close>)
    have dr: "cleared (release k v s) H (fold (release k) ws (release k v s))"
      by (rule box_facts(5)[OF b qt l(2)])
    show ?thesis unfolding eq using dr dl by (simp only: fold.simps cleared_def, fastforce)
  qed
  show "list_all intact vs \<and> roots_in s F \<and>
      (\<forall>t. (\<forall>i. heap_root i \<in> F \<longrightarrow> at_nat (heap_cells t) i = at_nat (heap_cells s) i) \<longrightarrow> unique_cons P Q t F vs) \<and>
      (\<exists>t G w. exec (\<lambda>k. list_v (clone_val k) vs) s w t \<and> unique_cons P Q t G w \<and> G \<subseteq> fresh_heap s \<and> appended s t) \<and>
      (\<forall>k. card F \<le> k \<longrightarrow> cleared s F (fold (release k) vs s))"
    apply (intro conjI)
    subgoal using box_facts(1)[OF a p] box_facts(1)[OF b q] by (simp add: eq)
    subgoal using rb by (simp add: roots_in_def eq)
    subgoal by (blast intro: fr)
    subgoal using cp out fresh appended_trans[OF c(4) d(4)] by blast
    subgoal by (blast intro: del)
    done
qed

lemma fields_exclusive:
  "list_all exclusive_shape Ps \<Longrightarrow> exclusive_fields (unique_fields Ps)"
  by (induction Ps) (rule nil_exclusive, simp add: exclusive_cons)

lemma ctor_release:
  "release k (VCtor p n vs) s = fold (release k) vs s"
proof (cases k)
  case 0 then show ?thesis by (induction vs) simp_all
next
  case (Suc k') then show ?thesis by (induction vs arbitrary: s) simp_all
qed

lemma ctor_exclusive:
  assumes "list_all exclusive_shape Ps"
  shows "exclusive_shape (unique_ctor p n Ps)"
proof (rule box_lawsI)
  fix s F v assume "unique_ctor p n Ps s F v"
  then obtain vs where eq: "v = VCtor p n vs" and r: "unique_fields Ps s F vs"
    unfolding unique_ctor_def by blast
  note law = fields_exclusive[OF assms]
  obtain t G ws where c: "exec (\<lambda>k. list_v (clone_val k) vs) s ws t"
      "unique_fields Ps t G ws" "G \<subseteq> fresh_heap s" "appended s t"
    using box_facts(4)[OF law r] by blast
  have cp: "exec (\<lambda>k. clone_val k v) s (VCtor p n ws) t"
    apply (rule exec_shift) unfolding eq clone_val.simps rval.case
    by (rule exec_bind, rule c(1), rule exec_pure)
  show "intact v \<and> roots_in s F \<and>
      (\<forall>t. (\<forall>i. heap_root i \<in> F \<longrightarrow> at_nat (heap_cells t) i = at_nat (heap_cells s) i) \<longrightarrow> unique_ctor p n Ps t F v) \<and>
      (\<exists>t G w. exec (\<lambda>k. clone_val k v) s w t \<and> unique_ctor p n Ps t G w \<and> G \<subseteq> fresh_heap s \<and> appended s t) \<and>
      (\<forall>k. card F \<le> k \<longrightarrow> cleared s F (release k v s))"
    apply (intro conjI)
    subgoal by (simp only: eq intact_ctor box_facts(1)[OF law r])
    subgoal by (rule box_facts(2)[OF law r])
    subgoal unfolding unique_ctor_def using eq box_facts(3)[OF law r] by blast
    subgoal unfolding unique_ctor_def using c cp by blast
    subgoal unfolding eq ctor_release using box_facts(5)[OF law r] by blast
    done
qed

lemma box_exclusive:
  assumes law: "exclusive_shape P"
  shows "exclusive_shape (unique_box P)"
proof (rule box_lawsI)
  fix s F v assume "unique_box P s F v"
  then obtain h x G where eq: "v = VBox h" "F = insert (heap_root h) G"
    and cell: "at_nat (heap_cells s) h = Some (BoxValue x)"
    and sub: "P s G x" and no: "heap_root h \<notin> G" unfolding unique_box_def by blast
  have len: "h < length (heap_cells s)" using cell by (auto split: if_splits)
  have rb: "roots_in s G" by (rule box_facts(2)[OF law sub])
  have fr: "unique_box P t F v"
    if keep: "\<forall>i. heap_root i \<in> F \<longrightarrow> at_nat (heap_cells t) i = at_nat (heap_cells s) i" for t
  proof -
    have "P t G x" by (rule box_facts(3)[OF law sub]) (use keep eq in auto)
    moreover have "at_nat (heap_cells t) h = Some (BoxValue x)"
      using keep cell eq(2) by (metis insertI1)
    ultimately show ?thesis unfolding unique_box_def using eq no by blast
  qed
  obtain t H w where c: "exec (\<lambda>k. clone_val k x) s w t"
    "P t H w" "H \<subseteq> fresh_heap s" "appended s t" using box_facts(4)[OF law sub] by blast
  let ?j = "length (heap_cells t)"
  let ?u = "t\<lparr>heap_cells := heap_cells t @ [BoxValue w]\<rparr>"
  have read: "exec (\<lambda>_. read_place (heap_root h)) s x s"
    by (simp only: exec_const read_heap_root[OF cell box_facts(1)[OF law sub]])
  have alloc: "exec (\<lambda>_. alloc_heap (BoxValue w)) t ?j ?u" by (simp add: alloc_heap_def)
  have cp: "exec (\<lambda>k. clone_val k v) s (VBox ?j) ?u"
    apply (rule exec_shift) unfolding eq clone_val.simps rval.case
    by (rule exec_bind[OF read], rule exec_bind[OF c(1)], rule exec_bind[OF alloc], rule exec_pure)
  have ap: "appended t ?u" by (simp add: appended_def)
  have fresh: "insert (heap_root ?j) H \<subseteq> fresh_heap s"
    using c(3) fresh_sub[OF c(4)] by (auto simp: fresh_heap_def)
  have out: "unique_box P ?u (insert (heap_root ?j) H) (VBox ?j)"
  proof -
    have "heap_root ?j \<notin> H"
      using roots_apart[OF box_facts(2)[OF law c(2)], of "{heap_root ?j}"]
      by (auto simp: fresh_heap_def)
    moreover have "at_nat (heap_cells ?u) ?j = Some (BoxValue w)" by simp
    ultimately show ?thesis using appended_frame[OF law c(2) ap] unfolding unique_box_def by blast
  qed
  have del: "cleared s F (release k v s)" if fuel: "card F \<le> k" for k
  proof -
    obtain k' where k: "k = Suc k'" "card G \<le> k'" using fuel eq(2) no roots_finite[OF rb]
      by (cases k) auto
    have rest: "P (free_cell h s) G x"
      by (rule box_facts(3)[OF law sub])
         (use no in \<open>auto simp: kill_lookup simp del: at_nat.simps\<close>)
    have dl: "cleared (free_cell h s) G (release k' x (free_cell h s))"
      by (rule box_facts(5)[OF law rest k(2)])
    have go: "release k v s = release k' x (free_cell h s)"
      by (simp add: k eq release_one_def strong_count_def cell del: at_nat.simps)
    show ?thesis unfolding go eq(2) cleared_def
      by (simp only: dl[unfolded cleared_def, rule_format] kill_lookup)
         (auto simp: len simp del: at_nat.simps)
  qed
  show "intact v \<and> roots_in s F \<and>
      (\<forall>t. (\<forall>i. heap_root i \<in> F \<longrightarrow> at_nat (heap_cells t) i = at_nat (heap_cells s) i) \<longrightarrow> unique_box P t F v) \<and>
      (\<exists>t G w. exec (\<lambda>k. clone_val k v) s w t \<and> unique_box P t G w \<and> G \<subseteq> fresh_heap s \<and> appended s t) \<and>
      (\<forall>k. card F \<le> k \<longrightarrow> cleared s F (release k v s))"
    apply (intro conjI)
    subgoal by (simp add: eq)
    subgoal using rb len by (auto simp: roots_in_def eq)
    subgoal by (blast intro: fr)
    subgoal using cp out fresh appended_trans[OF c(4) ap] by blast
    subgoal by (blast intro: del)
    done
qed

end
