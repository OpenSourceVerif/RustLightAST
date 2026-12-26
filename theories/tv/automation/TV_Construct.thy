theory TV_Construct
  imports TV_Trait_Call TV_Borrow_Call "RustLight_TV.TV_Next"
begin

text \<open>Expose the postcondition of a constructor expression, optionally
  under one checked nullary call. Neither the representation of the result
  nor the caller's cleanup is an input to the selection of rules.\<close>

lemma construct_unit:
  assumes "function_context ge p = None" "map_of (const_table ge) p = None"
    "map_of (ctor_table ge) p = Some (adt,FUnit)"
    "Q (VCtor adt (last p) []) s"
  shows "tv_expr_at ge fr (Expr (EPath (PathRef raw (Some p)) ts) (Some ty)) s Q"
  apply (rule expr_stepI)
  using assms by (simp add: eval_expr_step_def Let_def eval_path_def)

lemma construct_item:
  assumes item: "function_context ge p \<noteq> None" and call: "tv_call_at ge p [] s Q"
  shows "tv_expr_at ge fr
    (Expr (ECall (Expr (EPath (PathRef raw (Some p)) []) (Some ft)) [] []) (Some ty)) s Q"
  apply (rule resource_call, simp add: item)
  apply (rule borrow_item_path, simp add: item, rule tv_list_nil)
  by (simp only: rval.case eval_call_def[symmetric] call)

lemma construct_prepared:
  assumes prep: "prepare_call ge p [] = Some (env,m,theta,[],b)"
    and body: "reaches (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta [] b [])) s Q"
  shows "tv_call_at ge p [] s Q"
  using body by (simp only: reaches_def resource_prepared_exec[OF prep])

lemma construct_trait:
  assumes link: "tv_trait_body ge tr t name ts = Some (m,theta,[],r,b)"
    and scope: "block_functions ge = []"
    and body: "reaches (\<lambda>k. finish_call (run_body k (eval_fuel k) ge m theta [] b [])) s Q"
  shows "tv_expr_at ge fr (Expr (ETraitCall tr t name ts []) (Some ty)) s Q"
proof -
  have clear: "ge\<lparr>block_functions:=[]\<rparr> = ge" by (subst scope[symmetric]) simp
  show ?thesis by (tv_trait link, rule tv_list_nil, simp only: clear body)
qed

lemma construct_tail:
  assumes "tv_expr_at env \<lparr>variables=[], lexical_module=m, tenv=theta\<rparr> e s
    (\<lambda>v t. Q v (cleanup_from (length (stack_slots s)) (cleanup_from (length (stack_slots s)) t)))"
  shows "reaches (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta []
    (Body [] (Some e)) [])) s Q"
  apply (rule resource_normal_body, simp, simp only: zip_Nil)
  apply (rule tv_list_nil)
  apply (simp only: enter_block.simps list.map concat.simps Let_def if_True simp_thms)
  by (rule tv_block_nil, rule assms)

ML \<open>
structure TV_Construct =
struct
(* Match the concrete expression before resolving any static premises.
   Descend strictly under a tuple, box or unary constructor. Do not unfold
   recursive calls, or simplify the final postcondition. *)
fun step facts ctxt =
 let
  val link = SOLVED' (resolve_tac ctxt facts)
  val rule = match_tac ctxt
  fun value i st = FIRST' [
    rule @{thms construct_unit} THEN' link THEN' link THEN' link,
    rule @{thms tv_box_new} THEN' value,
    rule @{thms tv_lit} THEN'
      SOLVED' (simp_tac (ctxt addsimps @{thms literal_val_def}) THEN_ALL_NEW resolve_tac ctxt @{thms refl}),
    rule @{thms tv_tuple} THEN' values,
    rule @{thms ctor_path_call} THEN' link THEN' link THEN' link THEN' link THEN' value] i st
  and values i st = FIRST' [rule @{thms tv_list_nil},
    rule @{thms tv_list_cons} THEN' value THEN' values] i st
  val body = rule @{thms construct_tail} THEN' value
  val call = rule @{thms construct_prepared} THEN' link THEN' body
 in FIRST' [value, rule @{thms construct_trait} THEN' link THEN' link THEN' body,
            rule @{thms construct_item} THEN' link THEN' call, call] end
end
\<close>

method_setup tv_construct = \<open>Attrib.thms >> (fn links => fn ctxt =>
  SIMPLE_METHOD' (TV_Construct.step links ctxt))\<close>
end
