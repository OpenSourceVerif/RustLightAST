theory TV_Borrow_Call
  imports "RustLight_TV_Automation.TV_Resource_Entry"
begin

text \<open>The caller has already evaluated the wrapper's formal parameters.
  Resolve a known function item, then evaluate each borrow in order.\<close>

lemma borrow_item_path:
  assumes link: "item_callee ge (Expr (EPath (PathRef raw (Some p)) []) (Some ty))"
    and suffix: "Q (VFunction p) s"
  shows "tv_expr_at ge fr (Expr (EPath (PathRef raw (Some p)) []) (Some ty)) s Q"
  apply (rule expr_stepI)
  using link suffix by (simp add: eval_expr_step_def Let_def eval_path_def)

lemma tv_item_call_args:
  assumes link: "item_callee ge (Expr (EPath (PathRef raw (Some p)) []) (Some ft))"
    and args: "tv_args_at ge fr es s P"
    and call: "\<And>vs t. P vs t \<Longrightarrow> tv_call_at ge p vs t Q"
  shows "tv_expr_at ge fr
    (Expr (ECall (Expr (EPath (PathRef raw (Some p)) []) (Some ft)) [] es) (Some ty)) s Q"
  apply (rule resource_call[OF link], rule borrow_item_path[OF link])
  apply (rule reaches_weaken[OF args])
  apply (simp only: rval.case eval_call_def[symmetric])
  by (rule call, assumption)

lemma borrow_pass:
  "map_of (variables fr) uid = Some p \<Longrightarrow>
    tv_args_at ge fr rest s (\<lambda>xs. Q (VRef Shared p # xs)) \<Longrightarrow>
    tv_args_at ge fr (Expr (EBorrow Shared (Expr (EVar (Local n uid)) ann)) (Some ty)#rest) s Q"
  by (rule tv_list_cons, rule tv_borrow_var, assumption+)

ML \<open>
structure TV_Borrow_Call =
struct
fun pass links ctxt =
 let
   val lookup = SOLVED' (simp_tac ctxt THEN_ALL_NEW resolve_tac ctxt @{thms refl})
   val one = resolve_tac ctxt @{thms borrow_pass} THEN' lookup
   val simplify = put_simpset HOL_basic_ss ctxt addsimps
     @{thms enter_block.simps list.map concat.simps Let_def if_True HOL.simp_thms
       rval.case eval_call_def[symmetric]}
 in
   resolve_tac ctxt @{thms borrow_item_path} THEN'
   SOLVED' (resolve_tac ctxt links) THEN'
   one THEN' (REPEAT_DETERM o one) THEN'
   resolve_tac ctxt @{thms tv_list_nil} THEN' simp_tac simplify
 end
end
\<close>
method_setup tv_borrow_call = \<open>Attrib.thms >> (fn links => fn ctxt =>
  SIMPLE_METHOD' (TV_Borrow_Call.pass links ctxt))\<close>

end
