theory TV_Closed_Trait
imports "RustLight_TV_Direct.TV_Certificate"
begin
text \<open>The result concerns class-constrained calls in the exact, closed imported
 crate. An external implementation changes the environment and is out of scope.\<close>

fun needs_trait where
 "needs_trait g m (BTrait p args) = (length (lookup_path_hits g (trait_table g) m p) = 1)"
| "needs_trait _ _ _ = False"

fun requires_trait where
 "requires_trait g m (WType u bs) = (\<exists>b\<in>set bs. needs_trait g m b)"
| "requires_trait _ _ _ = False"

fun blocked_decl where
 "blocked_decl g m (FnDecl a v (FnSig n gs args rt ws) b) =
    (impl_table g = [] \<and> given_bounds g = [] \<and> (\<exists>w\<in>set ws. requires_trait g m w))"

definition blocked_path where
 "blocked_path g p \<longleftrightarrow> linked_context g p = None \<and> \<not> is_block_path g p \<and>
   (case function_context g p of None \<Rightarrow> False | Some (scope,m,f) \<Rightarrow>
    (case resolve_template scope m f of None \<Rightarrow> False | Some d \<Rightarrow>
        blocked_decl (scope\<lparr>late_types:=True\<rparr>) m d))"

lemma empty_mapD:
  "ty_map_options f xs = Some ys \<Longrightarrow> concat ys = [] \<Longrightarrow> x \<in> set xs \<Longrightarrow> f x = Some []"
 by (induction xs arbitrary: ys) (auto split: option.splits)

lemma empty_tableD:
 assumes "impl_table g=[]" "given_bounds g=[]" "admissible g goals"
 shows "goals = Some []"
proof (cases goals)
 case None then show ?thesis using assms by (simp add: admissible_def)
next
 case (Some xs)
 show ?thesis
 proof (cases xs)
  case Nil with Some show ?thesis by simp
 next
  case (Cons x xs')
  obtain tr t where x: "x=(tr,t)" by (cases x)
  have bad: "subgoals_for g x = None"
    by (simp add: x subgoals_for_def select_impl_def assms(1) List.map_filter_def)
  have stop: "solve_traits (Suc k) g [] [] (x # xs') = None" for k
    apply (subst solve_traits.simps)
    by (simp add: assms(2) bad)
  show ?thesis using assms(3) unfolding Some Cons admissible_def
    by (simp only: option.simps list.simps stop) simp
 qed
qed

lemma trait_goal_nonempty:
 assumes "needs_trait g m b"
 shows "bound_goals g m t b \<noteq> Some []"
 using assms by (cases b) (auto split: list.splits if_splits)

lemma where_goal_nonempty:
 assumes "requires_trait g m w"
 shows "(case w of WLifetime _ _ \<Rightarrow> Some []
    | WType u bs \<Rightarrow> do {t \<leftarrow> type_at g m theta self u; map_option concat (ty_map_options (bound_goals g m t) bs)})
          \<noteq> Some []"
 using assms
 apply (cases w)
  apply (simp_all split: option.splits)
 apply (auto split: option.splits)
 subgoal premises p for u bs x
 proof -
   obtain t ys where map: "ty_map_options (bound_goals g m t) bs = Some ys" "concat ys = []"
     using p(4) by (cases "type_at g m theta self u") (auto split: option.splits)
   show False using trait_goal_nonempty[OF p(3), of t] empty_mapD[OF map p(2)] by contradiction
 qed
 done

lemma disallowed:
 assumes "impl_table g=[]" "given_bounds g=[]" "\<exists>w\<in>set ws. requires_trait g m w"
 shows "\<not> admissible g (requirements g m theta self gs ws)"
proof
 assume "admissible g (requirements g m theta self gs ws)"
 from empty_tableD[OF assms(1,2) this] have req: "requirements g m theta self gs ws = Some []" .
 obtain w where w: "w \<in> set ws" "requires_trait g m w" using assms(3) by blast
 show False using req
   unfolding requirements_def Let_def
   apply (simp add: Option.bind_eq_Some_conv)
   apply (elim exE conjE)
   apply (rule where_goal_nonempty[OF w(2), of theta self, THEN notE])
   apply (rule empty_mapD[OF _ _ w(1)])
   by assumption simp
qed

lemma denied:
 "blocked_decl g m d \<Longrightarrow> check_specialization g m [] [] self theta self d = None"
proof -
 obtain a v sg b where d: "d = FnDecl a v sg b" by (cases d) simp
 show "blocked_decl g m d \<Longrightarrow> check_specialization g m [] [] self theta self d = None"
   unfolding d by (cases sg) (auto simp: disallowed)
qed

lemma no_call:
 assumes "blocked_path g p"
 shows "prepare_call g p ts = None"
proof -
 obtain scope m f d where props: "linked_context g p = None" "\<not> is_block_path g p"
  "function_context g p = Some (scope,m,f)" "resolve_template scope m f = Some d"
  "blocked_decl (scope\<lparr>late_types:=True\<rparr>) m d"
  using assms unfolding blocked_path_def by (auto split: option.splits prod.splits)
 have none: "check_instance scope m theta (inherent_self scope p) f = None" for theta
   by (simp add: check_instance_def props(4) denied[OF props(5)])
 obtain a v sg b where f: "f=FnDecl a v sg b" by (cases f) simp
 obtain n gs args rt ws where sg: "sg = FnSig n gs args rt ws" by (cases sg) simp
 have fail: "prepare_instance g p ts = None"
   unfolding prepare_instance_def
   by (cases "type_args gs ts") (simp_all add: props(2,3)[unfolded f sg] none[unfolded f sg])
 show ?thesis by (simp add: prepare_call_def props(1) fail)
qed
ML \<open>TV_Certificate.symbolic @{thms empty_mapD empty_tableD disallowed denied no_call}\<close>
end
