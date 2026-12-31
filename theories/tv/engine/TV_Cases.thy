theory TV_Cases
  imports TV_Compose
begin

text \<open>Keep the unknown context and the block universally quantified in
  residuals. Readiness is a separate judgment, not an assumption of R.\<close>

lemma tv_open_entry:
  assumes ready: "prepare_call ge p ts \<noteq> None"
    and body: "\<And>g m theta ps b. prepare_call ge p ts = Some (g,m,theta,ps,b) \<Longrightarrow>
      reaches (\<lambda>k. run_body k (eval_fuel k) g m theta ps b vs) s
        (\<lambda>v u. Q v (cleanup_from (length (stack_slots s)) u))"
  shows "reaches (\<lambda>k. p4_entry_call ge p ts k vs) s Q"
proof -
  from ready obtain g m theta ps b where eq: "prepare_call ge p ts = Some (g,m,theta,ps,b)"
    by (cases "prepare_call ge p ts") auto
  show ?thesis by (rule tv_prepared_call[OF eq body[OF eq]])
qed

lemmas tv_open_ground = tv_open_entry[where ts="[]",
    unfolded p4_entry_call_def eval_call_with_types_no_types]

lemma tv_smaller:
  fixes measure' :: "'a \<Rightarrow> nat" and S :: "('a,'b) fn_spec"
  assumes step: "\<And>x vs s. (\<And>y ws t. measure' y < measure' x \<Longrightarrow> fn_pre S y ws t \<Longrightarrow>
       reaches (\<lambda>k. p4_entry_call ge p [] k ws) t (fn_post S y (f y) ws t)) \<Longrightarrow>
     fn_pre S x vs s \<Longrightarrow>
       reaches (\<lambda>k. p4_entry_call ge p [] k vs) s (fn_post S x (f x) vs s)"
  shows "fn_refinement ge p f S"
  apply (rule tv_no_type_args[THEN iffD1])
  apply (rule tv_recursive_refinement[OF wf_measure[of measure']])
  by (rule step, auto)

text \<open>When the source operation matches, propagate its result shape
  downwards. Otherwise synthesize the result and prove equality at the join.\<close>
lemma forward_aligned:
  assumes prep: "prepare_call ge p [] = Some (g,m,[],ps,Body [] (Some e))"
    and args: "exec (\<lambda>k. bind_args k g ps vs) s bs u"
    and step: "tv_step g (enter_scope (empty_frame\<lparr>lexical_module := m\<rparr>) bs) u e v z"
    and clean: "cleanup_from (length (stack_slots s)) (cleanup_from (length (stack_slots u)) z) = t"
  shows "tv_call_at ge p vs s (\<lambda>v' t'. v' = v \<and> t' = t)"
  by (rule forward_body[OF prep args step refl clean])

lemma forward_clone_zero:
  "map_of (variables fr) uid = Some p \<Longrightarrow> run (read_place p) s = (ResVal x,s) \<Longrightarrow>
   reaches (\<lambda>k. clone_val k x) s (\<lambda>v u. v=a \<and> u=t) \<Longrightarrow>
   tv_step ge fr s (Expr (EMethod (Expr (EVar (Local n uid)) (Some ty))
      (AstIndex (word_of_int (int_of_integer 0))) [] []
      (Some [AstIndex (word_of_int (int_of_integer 0))])) (Some ty)) a t"
  using forward_clone[of fr uid p s x a t ge n ty]
  by (simp add: SYM_CLONE_def zero_ast_index_def)

lemma tv_unbounded_first:
  "\<not> source_covered (p4_calls ((b,p4_machine U128)#ds))
    (p4_spec ((b,p4_machine U128)#ds)
      (\<lambda>z. (b,p4_exact (VInt U128 (int (fst z)))) # rs z) result out)"
  apply (rule tv_unbounded_input[where encode="\<lambda>z. int (fst z)" and t=U128
     and x="(Suc (nat (high_int U128)),undefined)" and b=b and ds=ds
     and rs="rs (Suc (nat (high_int U128)),undefined)"])
  by (auto simp: p4_spec_def return_spec_def p4_calls_def)

end
