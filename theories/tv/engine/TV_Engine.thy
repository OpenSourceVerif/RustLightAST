theory TV_Engine
  imports TV_Cases TV_Static RustLight_TV_Direct.TV_Certificate
begin

lemma tv_links_step:
  "tv_links g (r # rs) \<Longrightarrow> tv_link g r"
  "tv_links g (r # rs) \<Longrightarrow> tv_links g rs"
  by (simp_all add: tv_links_def)

lemma tv_target_scope:
  "tv_decodes_args ds ins \<Longrightarrow> p4_scope ds vs s \<Longrightarrow> \<exists>x. p4_calls (ins x) vs s"
  by (rule tv_decode_calls, assumption, simp add: p4_scope_def)

lemma tv_machine_failure:
  "\<not> source_covered (p4_calls [(b,p4_machine U128)])
    (p4_spec [(b,p4_machine U128)] (\<lambda>n. [(b,p4_exact (VInt U128 (int n)))]) result out)"
  apply (rule tv_unbounded_input[where encode=int and t=U128 and x="Suc (nat (high_int U128))"
      and ds="[]" and rs="[]" and b=b])
  by (auto simp: p4_spec_def return_spec_def p4_calls_def)

end
