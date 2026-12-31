theory TV_Populate
imports "RustLight_TV_Automation.TV_Derive_Link"
begin

definition realizable :: "'v obs \<Rightarrow> bool" where
 "realizable P \<longleftrightarrow> (\<forall>s. \<exists>t F v. appended s t \<and> F \<subseteq> fresh_heap s \<and> P t F v)"
definition constructible where
 "constructible P \<longleftrightarrow> exclusive_shape P \<and> realizable P"

lemma make_bit: "constructible (bit_shape b)"
 unfolding constructible_def realizable_def
 apply (rule conjI[OF bit_exclusive], rule allI)
 subgoal for s
  by (rule exI[of _ s], rule exI[of _ "{}"], rule exI[of _ "VBool b"])
     (simp add: appended_def shape_of_def rel_scalar_def)
 done

lemma realize_pair:
 assumes "constructible P" "realizable Q"
 obtains t F v G w where "appended s t" "F \<union> G \<subseteq> fresh_heap s" "F \<inter> G = {}"
  "P t F v" "Q t G w"
proof -
 obtain m F v where p: "appended s m" "F \<subseteq> fresh_heap s" "P m F v"
   using assms(1) unfolding constructible_def realizable_def by blast
 obtain t G w where q: "appended m t" "G \<subseteq> fresh_heap m" "Q t G w"
   using assms(2) unfolding realizable_def by blast
 note law = assms(1)[unfolded constructible_def, THEN conjunct1]
 have p': "P t F v" by (rule appended_frame[OF law p(3) q(1)])
 have sep: "F \<inter> G = {}" by (rule roots_apart[OF box_facts(2)[OF law p(3)] q(2)])
 show ?thesis by (rule that[OF appended_trans[OF p(1) q(1)] _ sep p' q(3)])
   (use p(2) fresh_sub[OF p(1)] q(2) in blast)
qed

lemma realize_fields: "list_all constructible Ps \<Longrightarrow> realizable (unique_fields Ps)"
proof (induction Ps)
 case Nil show ?case unfolding realizable_def
   apply (intro allI)
   subgoal for s by (rule exI[of _ s], rule exI[of _ "{}"], rule exI[of _ "[]"]) (simp add: appended_def)
   done
next
 case (Cons P Ps)
 hence p: "constructible P" and q: "realizable (unique_fields Ps)" by simp_all
 show ?case unfolding realizable_def
 proof
  fix s
  obtain t F v G w where k: "appended s t" "F \<union> G \<subseteq> fresh_heap s" "F \<inter> G = {}"
    "P t F v" "unique_fields Ps t G w" by (rule realize_pair[OF p q, of s]) blast
  show "\<exists>t F v. appended s t \<and> F \<subseteq> fresh_heap s \<and> unique_fields (P # Ps) t F v"
    by (rule exI[of _ t], rule exI[of _ "F \<union> G"], rule exI[of _ "v # w"])
       (use k in \<open>auto simp: unique_cons_def; blast\<close>)
 qed
qed

lemma realize_ctorI: "list_all constructible Ps \<Longrightarrow> constructible (unique_ctor p n Ps)"
proof -
 assume ps: "list_all constructible Ps"
 have a: "list_all exclusive_shape Ps" using ps by (auto simp: list_all_iff constructible_def)
 have make: "realizable (unique_ctor p n Ps)"
 proof (unfold realizable_def, rule allI)
   fix s
   obtain t F vs where k: "appended s t" "F \<subseteq> fresh_heap s" "unique_fields Ps t F vs"
     using realize_fields[OF ps, unfolded realizable_def, rule_format, of s] by blast
   have c: "unique_ctor p n Ps t F (VCtor p n vs)" by (simp add: unique_ctor_def k)
   show "\<exists>t F v. appended s t \<and> F \<subseteq> fresh_heap s \<and> unique_ctor p n Ps t F v"
     by (rule exI[of _ t], rule exI[of _ F], rule exI[of _ "VCtor p n vs"], rule conjI[OF k(1) conjI[OF k(2) c]])
 qed
 show ?thesis unfolding constructible_def by (rule conjI[OF ctor_exclusive[OF a] make])
qed

lemma realize_boxI: "constructible P \<Longrightarrow> constructible (unique_box P)"
proof -
 assume p: "constructible P"
 note law = p[unfolded constructible_def, THEN conjunct1]
 show ?thesis unfolding constructible_def realizable_def
 proof (intro conjI allI)
  show "exclusive_shape (unique_box P)" by (rule box_exclusive[OF law])
 next
  fix s
  obtain m F v where k: "appended s m" "F \<subseteq> fresh_heap s" "P m F v"
    using p unfolding constructible_def realizable_def by blast
  let ?i = "length (heap_cells m)"
  let ?t = "m\<lparr>heap_cells:=heap_cells m @ [BoxValue v]\<rparr>"
  have add: "appended m ?t" by (simp add: appended_def)
  have dis: "heap_root ?i \<notin> F" using box_facts(2)[OF law k(3)] by (auto simp: roots_in_def)
  have fresh: "heap_root ?i \<in> fresh_heap s" using k(1) by (auto simp: appended_def fresh_heap_def)
  have b: "unique_box P ?t (insert (heap_root ?i) F) (VBox ?i)"
   unfolding unique_box_def
   apply (rule exI[of _ ?i], rule exI[of _ v], rule exI[of _ F])
   using appended_frame[OF law k(3) add] dis by simp
  show "\<exists>t F v. appended s t \<and> F \<subseteq> fresh_heap s \<and> unique_box P t F v"
   using appended_trans[OF k(1) add] fresh k(2) b by blast
 qed
qed
ML \<open>TV_Certificate.symbolic @{thms realize_boxI make_bit realize_ctorI realize_pair realize_fields}\<close>

text \<open>All representations come from independent certificates of concrete
  enum layouts. The proof of realizability uses no layout oracle.\<close>
ML \<open>
structure TV_Populate =
struct
fun derive names ctxt =
 let
  fun one name (facts,ctxt) =
   let
    val enc = Syntax.read_term ctxt name
    val def = Proof_Context.get_thm ctxt (name ^ "_def")
    val T = domain_type (fastype_of enc)
    val (_,_,equations) = TV_Derive.info ctxt T
    val x = Free ("source",T)
    val goal = HOLogic.mk_Trueprop (@{term constructible} $ (enc $ x))
    val proof = Timeout.apply (Time.fromSeconds 120) (fn () =>
      Goal.prove ctxt ["source"] [] goal (fn {context,...} =>
       let val ss = put_simpset HOL_basic_ss context addsimps
         (def :: equations @ facts @ @{thms realize_ctorI realize_boxI make_bit list_all_simps simp_thms})
       in Induct.induct_tac context true [[SOME (NONE,(x,false))]] [] [] NONE [] 1
          THEN ALLGOALS (asm_full_simp_tac ss) end)) ()
    val _ = TV_Certificate.symbolic [proof]
    val ((_,ths),ctxt') = Local_Theory.note ((Binding.name (name ^ "_constructible"),[]),[proof]) ctxt
    val _ = writeln (space_implode "\t" ["REALIZABLE",name,Syntax.string_of_typ ctxt T,Thm.string_of_thm ctxt proof])
   in (the_single ths::facts,ctxt') end
 in snd (fold one names ([],ctxt)) end
end
\<close>
end
