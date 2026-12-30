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

lemma ctor_path_args:
  assumes nofn: "function_context ge p = None" and prep: "prepare_call ge p [] = None"
    and nc: "map_of (const_table ge) p = None"
    and ctor: "map_of (ctor_table ge) p = Some (adt,FTuple fs)"
    and args: "tv_args_at ge fr es (callee_memory s p)
          (\<lambda>xs t. length xs = length fs \<and> Q (VCtor adt (last p) xs) t)"
  shows "tv_expr_at ge fr (Expr (ECall (Expr (EPath (PathRef raw (Some p)) [])
          (Some ft)) [] es) (Some ty)) s Q"
proof -
  let ?j = "Place (StackSlot (length (stack_slots s))) []"
  let ?u = "callee_memory s p"
  have ptr: "tv_place_at ge fr (Expr (EPath (PathRef raw (Some p)) []) (Some ft)) s
    (\<lambda>q t. q = ?j \<and> t = ?u)"
    by (rule tv_place_rvalue, simp, rule expr_stepI)
       (simp add: Let_def eval_expr_step_def eval_path_def nofn nc ctor)
  have get: "exec (\<lambda>k. callable_place k ?j) ?u (?j,VFunction p) ?u"
    by (rule exec_shift) (simp add: exec_def read_place_def bind_v_def emit_def pure_v_def)
  have result: "tv_call_at ge p xs t Q"
    if q: "length xs = length fs \<and> Q (VCtor adt (last p) xs) t" for xs t
    by (rule call_stepI) (simp add: eval_call_step_def prep nofn ctor q[THEN conjunct1] q[THEN conjunct2])
  show ?thesis
    apply (rule expr_stepI, simp add: Let_def eval_expr_step_def nofn tv_selectors del: callable_place.simps operands.simps)
    apply (rule reaches_bind, rule reaches_weaken[OF ptr], elim conjE, hypsubst)
    apply (rule reaches_bind, rule reaches_from_exec[OF get])
    apply (simp only: prod.case apply_value_def rval.case eval_call_def[symmetric])
    apply (rule reaches_bind, simp only: reaches_operands)
    apply (rule reaches_weaken[OF args])
    by (simp only: apply_value_def rval.case eval_call_def[symmetric], rule result, assumption)
qed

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
   Descend strictly under a tuple, box or constructor. Do not unfold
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
    rule @{thms ctor_path_call} THEN' link THEN' link THEN' link THEN' link THEN' value,
    rule @{thms ctor_path_args} THEN' link THEN' link THEN' link THEN' link THEN'
      values THEN' rule @{thms conjI} THEN'
      SOLVED' (simp_tac (put_simpset HOL_basic_ss ctxt addsimps @{thms list.size}))] i st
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
