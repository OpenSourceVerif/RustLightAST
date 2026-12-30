theory TV_Callback
imports TV_Callback_Scope
begin

section \<open>Callable places and nested operands\<close>

lemma direct_callable:
 assumes obj: "observes s p = ResVal v" and fn: "is_function v"
 shows "exec (\<lambda>k. callable_place k p) s (p,v) s"
proof -
 have none: "pointer_place v = None" using fn by (cases v) auto
 show ?thesis by (rule exec_shift)
   (simp add: exec_def bind_v_def pure_v_def emit_def none obj[unfolded observes_read])
qed

lemma callback_append:
 assumes r: "rel_rc (bool_fn ge) s F (VRc h) f"
 shows "rel_rc (bool_fn ge) (s\<lparr>stack_slots := stack_slots s @ xs\<rparr>) F (VRc h) f"
 apply (rule wf_frame[where R="rel_rc (bool_fn ge)" and s=s])
    apply (rule wf_rel_pointer, rule wf_rel_fn)
   apply (rule r)
  apply (rule append_agreement[where xs=xs])
    apply simp
   apply simp
  apply (rule wf_valid[where R="rel_rc (bool_fn ge)" and v="VRc h" and a=f], rule wf_rel_pointer, rule wf_rel_fn, rule r)
 by (simp add: mem_extends_def)

lemma call_dereferenced:
 assumes lookup: "map_of (variables fr) i = Some q"
    and ptr: "observes s q = ResVal (VRc h)" and fn: "rel_rc (bool_fn ge) s K (VRc h) f"
    and arg: "tv_expr_at ge fr e s (returns_bool s x)"
 shows "tv_expr_at ge fr
    (Expr (ECall (Expr (EUnOp OpDeref
      (Expr (EVar (Local n i)) (Some (TyRc (TyDynFn [TyBool] TyBool)))))
      (Some (TyDynFn [TyBool] TyBool))) [] [e]) (Some TyBool)) s (returns_bool s (f x))"
proof -
 obtain F v where obj: "observes s (heap_root h) = ResVal v" and r: "bool_fn ge s F v f"
   by (rule rc_functionE[OF fn]) assumption+
 have get: "exec (\<lambda>k. callable_place k (heap_root h)) s (heap_root h,v) s"
   by (rule direct_callable[OF obj]) (use r in \<open>simp add: rel_fn_def\<close>)
 have act: "reaches (apply_at ge (heap_root h) v w) u (returns_bool s (f x))"
   if a: "returns_bool s x w u" for w u
 proof -
   have qu: "quiet s u" using a by simp
   have fn': "bool_fn ge u F v f" by (rule quiet_frame[OF wf_rel_fn], rule r, rule qu)
   have "agrees_on {heap_root h} s u" by (rule quiet_agrees[OF qu]) (simp add: obj)
   then have at: "observes u (heap_root h) = ResVal v" by (simp add: obj)
   obtain t where run: "exec (apply_at ge (heap_root h) v (VBool x)) u (VBool (f x)) t"
     and qt: "quiet u t" by (rule bool_invoke[OF fn' at])
   show ?thesis using a run quiet_trans[OF qu qt] unfolding reaches_def by auto
 qed
 show ?thesis
   apply (rule expr_stepI, simp add: eval_expr_step_def Let_def tv_selectors
     del: callable_place.simps operands.simps)
   apply (rule reaches_bind, rule tv_place_deref, rule tv_place_var[OF lookup])
   apply (rule exI[of _ "VRc h"], rule exI[of _ "heap_root h"])
   apply (rule conjI[OF ptr[unfolded observes_read]], rule conjI, simp)
   apply (rule reaches_bind,rule reaches_from_exec[OF get],simp only: prod.case)
   apply (rule reaches_bind, simp only: reaches_operands)
   apply (rule tv_list_cons, rule reaches_weaken[OF arg], rule tv_list_nil)
   by (rule act)
qed


section \<open>Parameter retirement independent of the number of callbacks\<close>
abbreviation extend_slots where
 "extend_slots s xs \<equiv> s\<lparr>stack_slots := stack_slots s @ xs\<rparr>"

lemma callback_cleanup:
 assumes prefix: "quiet (extend_slots s xs) t"
     and slots: "\<And>z. fold drop_slot (rev xs) z = fold drop_value (rev vs) z"
 shows "callback_effect a vs s v (cleanup_from (length (stack_slots s))
    (cleanup_from (length (stack_slots (extend_slots s xs))) t))"
proof -
 obtain n where st: "t=extend_slots s (xs @ replicate n StackDead)"
   using prefix by (cases s; cases t; auto simp: quiet_def)
 have dead: "(drop_slot StackDead ^^ j) u = u" for j u by (induction j) simp_all
 have drops: "fold drop_value ws (s\<lparr>stack_slots:=zs\<rparr>) =
         (fold drop_value ws s)\<lparr>stack_slots:=zs\<rparr>" for ws zs
   by (induction ws arbitrary:s) simp_all
 have inner: "cleanup_from (length (stack_slots (extend_slots s xs))) t = t"
   unfolding st by (simp add: cleanup_from_def retire_from_def dead)
 show ?thesis unfolding inner callback_effect_def st
   apply (rule conjI)
    apply (simp add: cleanup_from_def retire_from_def dead slots drops)
   by (rule exI[of _ "length xs + n"], simp add: cleanup_from_def retire_from_def dead slots drops)
qed

lemma callback_tail:
 assumes slots: "\<And>z. fold drop_slot (rev xs) z = fold drop_value (rev vs) z"
     and body: "tv_expr_at env fr e (extend_slots s xs) (returns_bool (extend_slots s xs) b)"
 shows "tv_body_at env fr (Body [] (Some e)) (extend_slots s xs)
     (\<lambda>v t. v = VBool b \<and> callback_effect a vs s v (cleanup_from (length (stack_slots s)) t))"
 apply (rule tv_block_nil, rule reaches_weaken[OF body])
 by (elim conjE, intro conjI, assumption, rule callback_cleanup, assumption, rule slots)

lemma callback_entry:
 assumes prep: "prepare_call ge p ts = Some (env,m,theta,ps,body)"
    and step: "\<And>x vs s. R x vs s \<Longrightarrow>
      reaches (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta ps body vs)) s
       (\<lambda>v t. v = VBool (f x) \<and> callback_effect x vs s v t)"
 shows "instance_refinement ge p ts f (callback_spec ge n R)"
 unfolding instance_refinement_def
 apply (intro allI impI)
 apply (rule reaches_shift)
 unfolding eval_call_with_types_prepared[OF prep] callback_spec_def interface_def fn_pre_def fn_post_def
 by (simp only: fn_spec.select_convs, elim conjE, rule step,assumption)

lemma callback_parameters:
 "parameter_memory ge (TyRc t) (VRc h) s = extend_slots s [StackMoved,StackValue (VRc h)]"
 "parameter_memory ge TyBool (VBool x) s = extend_slots s [StackValue (VBool x),StackValue (VBool x)]"
 "extend_slots (extend_slots s xs) ys = extend_slots s (xs @ ys)"
 by (simp_all add: parameter_memory_def)


ML \<open>
structure TV_Callback =
struct
fun prove prep equations ctxt =
 let
   val rule = resolve_tac ctxt
   val calc = ctxt addsimps @{thms parameter_memory_def nth_append read_place_def
     bind_v_def pure_v_def emit_def observes_read}
   val side = SOLVED' (simp_tac calc THEN_ALL_NEW rule @{thms refl})
   val scope = put_simpset HOL_basic_ss ctxt addsimps
     @{thms with_callback_def last_bit_def}
   val norm = put_simpset HOL_basic_ss ctxt addsimps (equations @
     @{thms case_prod_beta callback_parameters append.simps list.map concat.simps
       Let_def if_True simp_thms enter_block.simps})
   val start = rule [@{thm callback_entry} OF [prep]] THEN' full_simp_tac scope THEN'
     (REPEAT_DETERM o eresolve_tac ctxt @{thms exE conjE}) THEN'
     (REPEAT_DETERM o hyp_subst_tac ctxt) THEN'
     rule @{thms resource_normal_body} THEN' side
   val layout = put_simpset HOL_basic_ss ctxt addsimps
     @{thms zip_Cons_Cons zip_Nil list.map append.simps concat.simps enter_block.simps Let_def if_True simp_thms}
   val bind = simp_tac layout THEN'
     (REPEAT_DETERM o (rule @{thms resource_var} THEN' side)) THEN'
     rule @{thms tv_list_nil} THEN' simp_tac norm
   val use = rule @{thms call_dereferenced} THEN' side THEN' side THEN'
     (if Config.get ctxt TV_Heap_Exit.carry then rule @{thms callback_append} THEN' assume_tac ctxt
      else assume_tac ctxt)
   val clone = rule @{thms tv_clone_var_exact[unfolded SYM_CLONE_def zero_ast_index_def]} THEN'
     side THEN' side THEN' rule @{thms same_clone} THEN' rule @{thms same_bit_clone} THEN' side
   val copy = rule @{thms tv_var_copy} THEN' side THEN' side THEN' side THEN' side
 in start THEN' bind THEN' rule @{thms callback_tail} THEN' side THEN'
    (REPEAT_DETERM o use) THEN' (TRY o (clone ORELSE' copy)) end
end
\<close>

end
