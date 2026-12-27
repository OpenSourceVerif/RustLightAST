theory TV_Instance_Value
imports TV_Product_Exit "RustLight_TV.TV_Composition"
begin

section \<open>Execution at an explicit type instantiation\<close>

definition instance_refinement where
 "instance_refinement ge p ts f S \<longleftrightarrow> (\<forall>x vs s. fn_pre S x vs s \<longrightarrow>
    tv_instance_at ge p ts vs s (fn_post S x (f x) vs s))"

lemma instance_empty:
 "instance_refinement ge p [] f S \<longleftrightarrow> fn_refinement ge p f S"
 by (simp only: instance_refinement_def instance_no_types fn_refinement_def)

lemma instance_execution:
 "instance_refinement ge p ts f S \<longleftrightarrow>
   (\<forall>x vs s. fn_pre S x vs s \<longrightarrow> (\<exists>k v t.
     run (eval_call_with_types k ge p ts vs) s = (ResVal v,t) \<and> fn_post S x (f x) vs s v t))"
 by (simp only: instance_refinement_def instance_reaches_iff)

text \<open>The call shape is specified independently of the HOL encoding.
  The codec law checks its exact range. No memory restriction is needed
  for these by-value arguments. All caller slots and heap cells survive.\<close>
definition codec where "codec P a \<longleftrightarrow> (\<forall>v. P v \<longleftrightarrow> (\<exists>x. v = a x))"
definition bool_value where "bool_value v \<longleftrightarrow> (case v of VBool _ \<Rightarrow> True | _ \<Rightarrow> False)"
definition product_value where
 "product_value P Q v \<longleftrightarrow> (\<exists>l r. v = VTuple [l,r] \<and> P l \<and> Q r)"
definition product_encode where
 "product_encode a b x = VTuple [a (fst x), b (snd x)]"
definition one_value where "one_value P vs \<longleftrightarrow> (\<exists>v. vs = [v] \<and> P v)"
definition one_encode where "one_encode a x = [a x]"
definition value_scope where "value_scope P vs (s::memory) \<longleftrightarrow> P vs"
definition pure_values where
 "pure_values P a b = interface (value_scope P) (\<lambda>x vs _. vs = a x)
   (\<lambda>y _ _ v _. v = b y) (\<lambda>_ _ s _ t. quiet s t)"

lemma codec_bool: "codec bool_value VBool"
 unfolding codec_def bool_value_def by (intro allI, rename_tac v, case_tac v, auto)
lemma codec_product:
 "codec P a \<Longrightarrow> codec Q b \<Longrightarrow> codec (product_value P Q) (product_encode a b)"
 unfolding codec_def product_value_def product_encode_def
 by auto
lemma codec_one: "codec P a \<Longrightarrow> codec (one_value P) (one_encode a)"
 by (auto simp: codec_def one_value_def one_encode_def)

lemma pure_source:
 "codec P a \<Longrightarrow> source_covered (value_scope P) (pure_values P a b)"
 by (auto simp: source_covered_def pure_values_def interface_def value_scope_def codec_def)
lemma pure_target:
 "codec P a \<Longrightarrow> target_covered (value_scope P) (pure_values P a b)"
 by (auto simp: target_covered_def pure_values_def interface_def value_scope_def fn_pre_def codec_def)

lemma pure_entry:
 assumes prep: "prepare_call ge p ts = Some (env,m,theta,ps,body)"
    and step: "\<And>x s. reaches (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta ps body (a x))) s
        (\<lambda>v t. v = b (f x) \<and> quiet s t)"
 shows "instance_refinement ge p ts f (pure_values P a b)"
 unfolding instance_refinement_def
 apply (intro allI impI)
 apply (rule reaches_shift)
 unfolding eval_call_with_types_prepared[OF prep] pure_values_def interface_def fn_pre_def fn_post_def
 by (simp only: fn_spec.select_convs, elim conjE, hypsubst, rule step)

lemma same_tuple_clone:
 "exec (\<lambda>k. list_v (clone_val k) xs) s xs s \<Longrightarrow>
  exec (\<lambda>k. clone_val k (VTuple xs)) s (VTuple xs) s"
 by (rule exec_shift, simp only: clone_val.simps rval.case, rule exec_bind, assumption, rule exec_pure)

lemma bind_pattern_from:
 assumes test: "\<And>k. run (match_pattern (d+k) ge pat ty p) s = (ResVal (Some bs),s)"
  and bind: "reaches (\<lambda>_. commit_bindings ge bs) s Q"
 shows "reaches (\<lambda>k. bind_value k ge pat ty p) s Q"
 unfolding bind_value_def
 apply (rule reaches_bind)
 apply (rule reaches_from_exec[OF dispatch_test_from[OF test]])
 using bind by simp

text \<open>Compare a source product with the concrete tuple operands.
  Each operand passes its actual final memory to the next operand. Only
  the expected value is taken from the source equation.\<close>
definition aligned_value where
 "aligned_value ge fr e s x R \<longleftrightarrow> tv_expr_at ge fr e s (\<lambda>v t. v=x \<and> R t)"
definition aligned_values where
 "aligned_values ge fr es s xs R \<longleftrightarrow> tv_args_at ge fr es s (\<lambda>vs t. vs=xs \<and> R t)"

lemma aligned_tuple:
 "aligned_values ge fr es s xs R \<Longrightarrow>
  tv_expr_at ge fr (Expr (ETuple es) (Some ty)) s (\<lambda>v t. v = VTuple xs \<and> R t)"
 unfolding aligned_values_def by (rule tv_tuple, simp)
lemma aligned_cons:
 "aligned_value ge fr e s x (\<lambda>t. aligned_values ge fr es t xs R) \<Longrightarrow>
  aligned_values ge fr (e#es) s (x#xs) R"
 unfolding aligned_value_def aligned_values_def
 apply (rule tv_list_cons, erule reaches_weaken)
 by (elim conjE, hypsubst, simp)
lemma aligned_nil:
 "R s \<Longrightarrow> aligned_values ge fr [] s [] R"
 unfolding aligned_values_def by (rule tv_list_nil, simp)
lemmas aligned_open = aligned_value_def[THEN iffD2]


ML \<open>
structure TV_Instance_Value =
struct
val split_products = Attrib.setup_config_bool \<^binding>\<open>tv_split_products\<close> (K true)

(* A variable needs one unfolding. Every nested tuple contributes one
   more. Counting the tuple patterns of the body is a safe upper bound
   for this fragment. Dereferencing the outer shared reference takes a
   further step. The proof must show the test for all larger fuel. *)
fun pattern_bound shared ctxt prep =
 let
   fun succ t = HOLogic.mk_Suc t
   val d = Term.fold_aterms (fn Const (s,_) => if s = @{const_name PTuple} then succ else I
                                | _ => I) (Thm.concl_of prep) (succ (if shared then succ HOLogic.zero else HOLogic.zero))
 in Drule.infer_instantiate ctxt [(("d",0), Thm.cterm_of ctxt d)] end

(* Introduce product components before the first source rewrite. This
   exposes constructor patterns without new equations for the source. *)
fun decompose ctxt = if Config.get ctxt split_products then
      simp_tac (put_simpset HOL_basic_ss ctxt addsimps @{thms split_paired_all})
    else K all_tac

fun body mode prep equations links {shared,extra,loads} ctxt =
 let
  val rule = resolve_tac ctxt
  fun solved ss = SOLVED' (simp_tac ss THEN_ALL_NEW rule @{thms refl})
  val layout = put_simpset HOL_basic_ss ctxt addsimps
   @{thms one_encode_def product_encode_def list.size zip_Cons_Cons zip_Nil
    eval_block_def stmt.case concat.simps append.simps enter_block.simps list.map Let_def if_True simp_thms}
  val paired = case mode of TV_Forward.Pair => true | TV_Forward.Target => false
  val source = if paired then layout addsimps
    (equations @ @{thms case_prod_beta prod.case fst_conv snd_conv}) else layout
  val calc = ctxt addsimps extra addsimps
    @{thms parameter_memory_def nth_append read_place_def read_or_move_def
      move_place_def bind_v_def pure_v_def emit_def index_value_def positional_def checked_index_def
      at_index_def dispatch_idx commit_bindings_def list_update_append alloc_slot_def end_let_def
      cleanup_scope_def let_temps_def cleanup_from_def retire_from_def Let_def}
  val side = solved calc
  val ownership = solved (calc addsimps links delsimps @{thms builtin_copy.simps})
  val begin_call =
    rule @{thms resource_normal_body} THEN' solved layout THEN' simp_tac layout THEN'
    (REPEAT_DETERM o (rule @{thms resource_var} THEN' solved ctxt)) THEN'
    rule @{thms tv_list_nil} THEN' simp_tac source
  val bound = pattern_bound shared ctxt prep
  fun plan theorem = rule [bound theorem] THEN' solved (calc delsimps @{thms ctor_for_mono}) THEN'
    rule @{thms reaches_const} THEN' side
  val hit = plan @{thm dispatch_hit_from}
  val bind = plan @{thm bind_pattern_from}
  val tag = rule @{thms tv_match_arm tv_let_pattern} THEN' rule @{thms typeof_expr.simps}
  val place = rule @{thms tv_place_var tv_place_rvalue} THEN' side
  val local_clone = rule @{thms tv_clone_var_exact[unfolded SYM_CLONE_def zero_ast_index_def]} THEN'
    side THEN' side
  val ref_clone = rule loads THEN' side THEN' side THEN' side
  val clone = (local_clone ORELSE' ref_clone) THEN' rule @{thms same_clone} THEN'
    SOLVED' (REPEAT_ALL_NEW (rule @{thms same_tuple_clone same_ctor_clone same_fields_clone same_nil_clone same_bit_clone}))
  val copy = rule @{thms tv_var_copy} THEN' side THEN' (side ORELSE' ownership) THEN' side
  val move = rule @{thms tv_var_move} THEN' side THEN' ownership THEN' side
  val structural = rule @{thms tv_block_nil(1) tv_block_cons tv_tuple tv_list_cons tv_list_nil}
  val alloc = rule @{thms reaches_const} THEN' side
  val compare = if paired then
    rule @{thms aligned_tuple aligned_cons aligned_nil aligned_open} else K no_tac
  val proceed = rule @{thms conjI} THEN' side
  val step = FIRST' [compare,proceed,structural,rule @{thms tv_block} THEN' simp_tac layout,tag,place,clone,copy,move,hit,bind,alloc]
  val close = solved (calc addsimps (equations @
    @{thms case_prod_beta quiet_def retire_suffix numeral_eq_Suc release_field} @
    (if shared then [] else @{thms product_encode_def})))
 in begin_call THEN' (REPEAT_DETERM o step) THEN' (TRY o close) end

fun walk mode prep equations links ctxt =
  resolve_tac ctxt [@{thm pure_entry} OF [prep]] THEN' decompose ctxt THEN'
  body mode prep equations links {shared=false,extra=[],loads=[]} ctxt

fun prove mode prep equations ctxt = walk mode prep equations [] ctxt
end
\<close>
end
