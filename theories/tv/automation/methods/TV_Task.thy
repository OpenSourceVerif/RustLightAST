theory TV_Task
imports TV_Unified "RustLight_TV_Direct.TV_Certificate"
begin
section \<open>Coverage from a fixed call scope and the syntax of the contract\<close>
lemma scalar_src:
 "C = scalar_calls e \<Longrightarrow> source_covered C (scalar_spec e)"
 unfolding source_covered_def scalar_spec_def interface_def
 by (simp only: fn_spec.select_convs simp_thms, meson scalar_domain)
lemma scalar_tgt:
 "C = scalar_calls e \<Longrightarrow> target_covered C (scalar_spec e)"
 by (auto simp: target_covered_def scalar_spec_def fn_pre_def interface_def scalar_calls_def)
lemma case_src:
 "C = scalar_calls e \<Longrightarrow> source_covered C (case_spec e n)"
 unfolding source_covered_def case_spec_def interface_def
 by (simp only: fn_spec.select_convs simp_thms, meson scalar_domain)
lemma case_tgt:
 "C = scalar_calls e \<Longrightarrow> target_covered C (case_spec e n)"
 by (auto simp: target_covered_def case_spec_def fn_pre_def interface_def scalar_calls_def)
context peano_layout
begin
lemma chain_src: "source_covered calls owned_spec"
 unfolding source_covered_def interface_def owned_input_def calls_def legal_iff
 by (simp only: fn_spec.select_convs simp_thms) (metis all_inputs)
lemma chain_tgt: "target_covered calls owned_spec"
 using owned_cover by (auto simp: target_covered_def fn_pre_def interface_def)
end

ML \<open>
structure TV_Task =
struct
open TV_Forward
fun facts ctxt name = Proof_Context.get_thms ctxt name handle ERROR _ => []
fun equations ctxt source =
 (case facts ctxt (source ^ ".simps") of [] => facts ctxt (source ^ "_def") | ths => ths)
val codec_range = Attrib.setup_config_bool \<^binding>\<open>tv_codec_range\<close> (K true)
fun prove_cover constraints ctxt goal =
 let
  val c = conclusion goal
  val scope = at 0 c
  val rules = @{thms scalar_src scalar_tgt case_src case_tgt pure_source pure_target shared_source shared_target
    callback_source callback_target peano_layout.chain_src peano_layout.chain_tgt
    codec_one codec_product codec_bool family_step bit_last}
  val ds = case Term.head_of scope of Const(n,_) => facts ctxt (n ^ "_def") | _ => []
  (* A fixed multi-argument scope may spell out the encoded list and its
     range instead of using one_value. Prove their equality at that exact
     scope, with no restriction on arity or the bracketing of products. *)
  fun codec context = SUBGOAL (fn (g,i) =>
    if Config.get context codec_range andalso head (conclusion g) = "codec" then
      SELECT_GOAL (Clasimp.auto_tac (context addsimps
        @{thms codec_def codec_bool[unfolded codec_def]
          product_value_def product_encode_def one_value_def one_encode_def})) i
    else no_tac)
  fun solve context =
    let val rule = resolve_tac context
        val simp = context addsimps (@{thms scalar_calls_def image_iff} @ ds)
        fun eq i = (REPEAT_DETERM (rule @{thms ext} i) THEN Clasimp.auto_tac simp)
    in REPEAT_DETERM (rule (rules @ constraints) 1) THEN
       TRY (SOLVED' (codec context) 1) THEN TRY (eq 1) end
 in Goal.prove ctxt [] [] goal (fn {context,...} => solve context) end
fun validate source goal src tgt prep =
 let
   open TV_Certificate
   val c = conclusion goal
   val typed = head c = "instance_refinement"
   val _ = require (typed orelse head c = "fn_refinement") "not an execution goal"
   val spec = at (if typed then 4 else 3) c
   val _ = require (Term.exists_subterm (fn Const(n,_) => n=source | _ => false)
       (at (if typed then 3 else 2) c)) "source missing from execution goal"
   val a = conclusion src
   val b = conclusion tgt
   val _ = require (head a="source_covered" andalso head b="target_covered" andalso
     at 0 a aconv at 0 b andalso at 1 a aconv spec andalso at 1 b aconv spec) "contract mismatch"
   val (link,rhs) = HOLogic.dest_eq (conclusion (Thm.prop_of prep))
   val _ = require (closed prep andalso head link="prepare_call" andalso head rhs="Some"
      andalso at 0 link aconv at 0 c andalso at 1 link aconv at 1 c
      andalso (if typed then at 2 link aconv at 2 c else null (HOLogic.dest_list (at 2 link))))
      "call mismatch"
 in () end

fun derive_using (links,shapes) coverage ctxt source goal src tgt locale patterns =
 let
   val prep = Proof_Context.get_thm ctxt (Long_Name.base_name source ^ "_prepared")
   val _ = validate source goal src tgt prep
   val eqs = equations ctxt source
   val _ = TV_Certificate.require (not (null eqs)) "missing source equations"
   val data:TV_Unified.facts = {prep=prep,locale=locale,patterns=patterns,equations=eqs,
        links=links,items=[],api=[],legal=[],laws=[],exact=[],specs=[],shapes=shapes}
   val t = Timing.start ()
   val proof = Goal.prove ctxt [] [] goal (fn {context,...} =>
         TV_Unified.prove TV_Forward.Pair false data context 1)
   val elapsed = Timing.result t
   val ctime = Timing.start ()
   val cov = map (coverage ctxt locale) [src,tgt]
   val covered = Timing.result ctime
   val _ = TV_Certificate.symbolic cov
   val _ = TV_Certificate.require (TV_Certificate.same goal proof andalso
        forall TV_Certificate.closed (proof::cov) andalso
        ListPair.allEq (fn (t,th) => TV_Certificate.same t th) ([src,tgt],cov))
        "open or altered task"
   val _ = writeln (space_implode "\t" ["BUILT",source,Time.toString (#elapsed elapsed),
            Time.toString (#elapsed covered),string_of_int (length eqs),string_of_int (length patterns)])
 in (prep,prep::patterns @ links,cov,proof) end

fun derive_with coverage = derive_using ([],[]) coverage

fun derive ctxt =
 let fun cover context locale =
       prove_cover (if locale="" then [] else facts context (locale^".peano_layout_axioms")) context
 in derive_with cover ctxt end
end
\<close>
end
