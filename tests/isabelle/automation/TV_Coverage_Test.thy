theory TV_Coverage_Test
imports "RustLight_TV_Coverage.TV_Populate" "RustLight_TV_Coverage.TV_Closed_Trait" TV_Automation_Test
begin
local_setup \<open>TV_Populate.derive ["flag_rep","trail_rep"]\<close>

lemma two_trails:
  "\<exists>t F v G w. appended (s::memory) t \<and> F \<union> G \<subseteq> fresh_heap s \<and> F \<inter> G = {} \<and>
     trail_rep a t F v \<and> trail_rep b t G w"
  by (rule realize_pair[OF trail_rep_constructible[of a]
      trail_rep_constructible[of b, unfolded constructible_def, THEN conjunct2], of s]) blast

lemma no_magic_inhabitant: "\<not> constructible (\<lambda>_ _ _. False)"
  by (simp add: constructible_def TV_Populate.realizable_def)

lemma given_bound_excluded:
  "given_bounds g \<noteq> [] \<Longrightarrow> \<not> blocked_decl g m (FnDecl attrs vis (FnSig n gs args ret ws) b)"
  by simp

lemma no_predicate_excluded:
  "\<not> blocked_decl g m (FnDecl attrs vis (FnSig n gs args ret []) b)"
  by simp

ML \<open>
TV_Certificate.symbolic @{thms two_trails no_magic_inhabitant given_bound_excluded
 no_predicate_excluded flag_rep_constructible trail_rep_constructible no_call}
\<close>
end
