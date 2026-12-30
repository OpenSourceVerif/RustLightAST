theory TV_Exact_Copy
imports TV_Unified TV_Recursive_Operands TV_Shape_Domain
begin

section \<open>Exact allocation by a structural copy\<close>

text \<open>Exclusivity alone permits unused new cells. For a contract
  that accounts for every allocation, inductively prove that a copy
  owns the entire extension and that a live value fixes its footprint.
  The frame rule changes only the memory used to start the copy.\<close>

definition covers_new where
 "covers_new s t F \<longleftrightarrow>
   (\<forall>i. length (heap_cells s) \<le> i \<longrightarrow> i < length (heap_cells t) \<longrightarrow> heap_root i \<in> F)"
definition live_roots where
 "live_roots s F \<longleftrightarrow> (\<forall>i. heap_root i \<in> F \<longrightarrow> at_nat (heap_cells s) i \<noteq> Some HeapDead)"
definition exact_copy where
 "exact_copy (P::'a obs) cp \<longleftrightarrow>
  (\<forall>s F v. P s F v \<longrightarrow> live_roots s F \<and>
    (\<exists>t G w. exec (\<lambda>k. cp k v) s w t \<and> P t G w \<and>
      G \<subseteq> fresh_heap s \<and> appended s t \<and> covers_new s t G))"
definition packed_shape where
 "packed_shape P \<longleftrightarrow> exclusive_shape P \<and> exact_copy P clone_val"

lemma packed_law: "packed_shape P \<Longrightarrow> exclusive_shape P" unfolding packed_shape_def by blast
lemma packed_copy: "packed_shape P \<Longrightarrow> exact_copy P clone_val" unfolding packed_shape_def by blast
lemma copied:
 assumes "exact_copy P cp" "P s F v"
 shows "live_roots s F"
  "\<exists>t G w. exec (\<lambda>k. cp k v) s w t \<and> P t G w \<and>
      G \<subseteq> fresh_heap s \<and> appended s t \<and> covers_new s t G"
 using assms unfolding exact_copy_def by blast+
lemma packed_unique:
 assumes a: "packed_shape P" "P s F x" and b: "packed_shape Q" "Q s G x"
 shows "F = G"
proof -
 have eq: "(if heap_root i \<in> F then Some HeapDead else at_nat (heap_cells s) i) =
           (if heap_root i \<in> G then Some HeapDead else at_nat (heap_cells s) i)" for i
   using box_drop[OF packed_law[OF a(1)] a(2)] box_drop[OF packed_law[OF b(1)] b(2)]
   unfolding cleared_def by metis
 have mem: "heap_root i \<in> F \<longleftrightarrow> heap_root i \<in> G" for i
   using eq[of i] copied(1)[OF packed_copy[OF a(1)] a(2)] copied(1)[OF packed_copy[OF b(1)] b(2)]
   unfolding live_roots_def by (cases "heap_root i \<in> F"; cases "heap_root i \<in> G"; auto)
 show ?thesis using box_facts(2)[OF packed_law[OF a(1)] a(2)] box_facts(2)[OF packed_law[OF b(1)] b(2)]
    unfolding roots_in_def by (auto dest: subsetD intro: mem[THEN iffD1] mem[THEN iffD2])
qed
lemma packed_key:
 "packed_shape P \<Longrightarrow> P s F v \<Longrightarrow> P s G v \<longleftrightarrow> G=F"
 by (metis packed_unique)

lemma packed_bit: "packed_shape (bit_shape b)"
proof -
 have c: "exec (\<lambda>k. clone_val k (VBool b)) s (VBool b) s" for s
    by (rule exec_shift, simp add: pure_v_def emit_def)
 show ?thesis unfolding packed_shape_def
   apply (rule conjI[OF bit_exclusive])
   unfolding exact_copy_def shape_of_def rel_scalar_def live_roots_def
   by (auto, rule exI, rule conjI, rule c, simp add: covers_new_def appended_def)
qed

lemma copy_nil: "exact_copy (unique_fields []) (\<lambda>k. list_v (clone_val k))"
 by (simp add: exact_copy_def live_roots_def covers_new_def appended_def pure_v_def emit_def)
lemma copy_cons:
 assumes a: "packed_shape P" and b: "exclusive_fields Q" and c: "exact_copy Q (\<lambda>k. list_v (clone_val k))"
 shows "exact_copy (unique_cons P Q) (\<lambda>k. list_v (clone_val k))"
proof (unfold exact_copy_def, intro allI impI)
 fix s F vs assume "unique_cons P Q s F vs"
 then obtain v ws G H where eq: "vs=v#ws" "F=G \<union> H" and p: "P s G v" and q: "Q s H ws"
   unfolding unique_cons_def by blast
 have live: "live_roots s F" using copied(1)[OF packed_copy[OF a] p] copied(1)[OF c q] eq unfolding live_roots_def by blast
 obtain t G' v' where f: "exec (\<lambda>k. clone_val k v) s v' t" "P t G' v'"
   "G' \<subseteq> fresh_heap s" "appended s t" "covers_new s t G'" using copied(2)[OF packed_copy[OF a] p] by blast
 obtain u H' ws' where d: "exec (\<lambda>k. list_v (clone_val k) ws) t ws' u" "Q u H' ws'"
   "H' \<subseteq> fresh_heap t" "appended t u" "covers_new t u H'"
   using copied(2)[OF c appended_frame[OF b q f(4)]] by blast
 have cp: "exec (\<lambda>k. list_v (clone_val k) vs) s (v'#ws') u"
   unfolding eq by (rule exec_list_cons[where f=clone_val, OF f(1) d(1)])
 note law=packed_law[OF a]
 have out: "unique_cons P Q u (G' \<union> H') (v'#ws')"
    using roots_apart[OF box_facts(2)[OF law f(2)] d(3)] appended_frame[OF law f(2) d(4)] d(2)
    unfolding unique_cons_def by blast
 have fresh: "G' \<union> H' \<subseteq> fresh_heap s" using f(3) fresh_sub[OF f(4)] d(3) by blast
 have all: "covers_new s u (G' \<union> H')" using f(5) d(5) unfolding covers_new_def by (meson UnI1 UnI2 not_less)
 show "live_roots s F \<and> (\<exists>t G w. exec (\<lambda>k. list_v (clone_val k) vs) s w t \<and>
       unique_cons P Q t G w \<and> G \<subseteq> fresh_heap s \<and> appended s t \<and> covers_new s t G)"
   using live cp out fresh appended_trans[OF f(4) d(4)] all by blast
qed

lemma packed_fields:
 "list_all packed_shape Ps \<Longrightarrow> exclusive_fields (unique_fields Ps) \<and>
    exact_copy (unique_fields Ps) (\<lambda>k. list_v (clone_val k))"
 by (induction Ps) (auto simp only: list_all_simps unique_fields.simps(2) intro: nil_exclusive copy_nil exclusive_cons packed_law copy_cons)

lemma packed_ctor:
 assumes h: "list_all packed_shape Ps"
 shows "packed_shape (unique_ctor p n Ps)"
proof (unfold packed_shape_def, rule conjI)
 show "exclusive_shape (unique_ctor p n Ps)"
   by (rule ctor_exclusive, use h in \<open>auto simp: list_all_iff packed_shape_def\<close>)
 show "exact_copy (unique_ctor p n Ps) clone_val"
 proof (unfold exact_copy_def, intro allI impI)
  fix s F v assume "unique_ctor p n Ps s F v"
  then obtain vs where eq: "v = VCtor p n vs" and r: "unique_fields Ps s F vs"
    unfolding unique_ctor_def by blast
  note copy=copied[OF packed_fields[OF h,THEN conjunct2] r]
  obtain t G ws where c: "exec (\<lambda>k. list_v (clone_val k) vs) s ws t"
     "unique_fields Ps t G ws" "G \<subseteq> fresh_heap s" "appended s t" "covers_new s t G"
    using copy(2) by blast
  have cp: "exec (\<lambda>k. clone_val k v) s (VCtor p n ws) t"
    apply (rule exec_shift) unfolding eq clone_val.simps rval.case
    by (rule exec_bind, rule c(1), rule exec_pure)
  show "live_roots s F \<and> (\<exists>t G w. exec (\<lambda>k. clone_val k v) s w t \<and>
       unique_ctor p n Ps t G w \<and> G \<subseteq> fresh_heap s \<and> appended s t \<and> covers_new s t G)"
     using copy(1) c cp unfolding unique_ctor_def by blast
 qed
qed
lemma packed_box:
 assumes h: "packed_shape P"
 shows "packed_shape (unique_box P)"
proof (unfold packed_shape_def, rule conjI[OF box_exclusive[OF packed_law[OF h]]], unfold exact_copy_def, intro allI impI)
 fix s F v assume "unique_box P s F v"
 then obtain i x G where eq: "v = VBox i" "F = insert (heap_root i) G"
    and cell: "at_nat (heap_cells s) i = Some (BoxValue x)"
    and sub: "P s G x" unfolding unique_box_def by blast
 note law=packed_law[OF h]
 note copy=copied[OF packed_copy[OF h] sub]
 have live: "live_roots s F" using copy(1) cell unfolding live_roots_def eq by (auto simp del: at_nat.simps)
 obtain t H w where c: "exec (\<lambda>k. clone_val k x) s w t"
    "P t H w" "H \<subseteq> fresh_heap s" "appended s t" "covers_new s t H" using copy(2) by blast
 let ?j = "length (heap_cells t)"
 let ?u = "t\<lparr>heap_cells := heap_cells t @ [BoxValue w]\<rparr>"
 have read: "exec (\<lambda>_. read_place (heap_root i)) s x s"
    by (simp only: exec_const read_heap_root[OF cell box_facts(1)[OF law sub]])
 have alloc: "exec (\<lambda>_. alloc_heap (BoxValue w)) t ?j ?u" by (simp add: alloc_heap_def)
 have cp: "exec (\<lambda>k. clone_val k v) s (VBox ?j) ?u"
    apply (rule exec_shift) unfolding eq clone_val.simps rval.case
    by (rule exec_bind[OF read], rule exec_bind[OF c(1)], rule exec_bind[OF alloc], rule exec_pure)
 have ap: "appended t ?u" by (simp add: appended_def)
 have fresh: "insert (heap_root ?j) H \<subseteq> fresh_heap s"
    using c(3) fresh_sub[OF c(4)] by (auto simp: fresh_heap_def)
 have out: "unique_box P ?u (insert (heap_root ?j) H) (VBox ?j)"
   by (rule box_join[OF law c(2)],simp,simp,rule region_after[OF box_facts(2)[OF law c(2)]],simp)
 have all: "covers_new s ?u (insert (heap_root ?j) H)"
   using c(5) unfolding covers_new_def by (auto simp: less_Suc_eq)
 show "live_roots s F \<and> (\<exists>t G w. exec (\<lambda>k. clone_val k v) s w t \<and>
       unique_box P t G w \<and> G \<subseteq> fresh_heap s \<and> appended s t \<and> covers_new s t G)"
   using live cp out fresh appended_trans[OF c(4) ap] all by blast
qed

lemma copy_in_frame:
 assumes shape: "packed_shape P" and rep: "P s F x"
   and kept: "\<And>i. heap_root i \<in> F \<Longrightarrow> at_nat (heap_cells u) i = at_nat (heap_cells s) i"
   and cont: "\<And>w t G. P t G w \<Longrightarrow> G \<subseteq> fresh_heap u \<Longrightarrow> appended u t \<Longrightarrow> covers_new u t G \<Longrightarrow> Q w t"
 shows "reaches (\<lambda>k. clone_val k x) u Q"
proof -
 have at_u: "P u F x" by (rule box_facts(3)[OF packed_law[OF shape] rep kept])
 obtain w t G where run: "exec (\<lambda>k. clone_val k x) u w t"
   and data: "P t G w" "G \<subseteq> fresh_heap u" "appended u t" "covers_new u t G"
   using copied(2)[OF packed_copy[OF shape] at_u] by blast
 show ?thesis by (rule reaches_from_exec[OF run], rule cont[OF data])
qed

ML \<open>
structure TV_Exact_Copy =
struct
fun prove_on ctxt enc pred rules defs =
 let
   val T = domain_type (fastype_of enc)
   val x = Free (singleton (Name.variant_list (Term.add_free_names enc [])) "candidate",T)
   val goal = HOLogic.mk_Trueprop (pred (enc $ x))
   val ss = put_simpset HOL_basic_ss ctxt addsimps (defs @ rules @ @{thms list_all_simps simp_thms})
 in Goal.prove ctxt [fst (dest_Free x)] [] goal (fn {context,...} =>
    Induct.induct_tac context true [[SOME (NONE,(x,false))]] [] [] NONE [] 1 THEN
    ALLGOALS (asm_full_simp_tac (put_simpset (simpset_of ss) context))) end
fun packed ctxt defs th =
 let
   val enc = case TV_Forward.conclusion (Thm.prop_of th) of
      Const (@{const_name box_laws},_) $ (r $ Var _) $ _ $ _ $ _ => r
    | _ => raise Match
 in prove_on ctxt enc (fn y => @{term packed_shape} $ y)
    @{thms packed_ctor packed_box packed_bit} defs end
end
\<close>
end
