theory TV_Recursive_Cover
imports TV_Recursive_Entry TV_Task
begin

section \<open>Two coverage directions for unilateral value and read inputs\<close>
text \<open>The output and effect predicates remain parameters of these rules.\<close>
context peano_layout
begin

abbreviation pair_in where
  "pair_in n vs s \<equiv> \<exists>x F. vs = [x] \<and> rep s F x n"
abbreviation shared_in_shape where
  "shared_in_shape n vs s \<equiv> \<exists>r ps x F. vs = [VRef Shared (Place r ps)] \<and>
   Option.bind (root_value s r) (project_value ps) = Some x \<and> rep s F x n"
abbreviation shared_scope_shape where
  "shared_scope_shape vs s \<equiv> \<exists>r ps x. vs = [VRef Shared (Place r ps)] \<and>
   Option.bind (root_value s r) (project_value ps) = Some x \<and> legal_nat s x"

lemma unary_owned:
 "source_covered calls (interface calls pair_in B E)"
 "target_covered calls (interface calls pair_in B E)"
proof -
 have total: "\<exists>vs s. calls vs s \<and> pair_in n vs s" for n
  using all_inputs[of n] unfolding calls_def legal_iff by blast
 show "source_covered calls (interface calls pair_in B E)"
  unfolding source_covered_def interface_def
  by (simp only: fn_spec.select_convs simp_thms) (meson total)
 show "target_covered calls (interface calls pair_in B E)"
  unfolding target_covered_def fn_pre_def interface_def
  by (simp only: fn_spec.select_convs simp_thms) (unfold calls_def legal_iff, blast)
qed

lemma unary_read:
 "source_covered shared_scope_shape (interface shared_scope_shape shared_in_shape B E)"
 "target_covered shared_scope_shape (interface shared_scope_shape shared_in_shape B E)"
proof -
 have total: "\<exists>vs s. shared_scope_shape vs s \<and> shared_in_shape n vs s" for n
 proof -
  obtain s F v where a: "rep s F v n" using all_inputs by blast
  let ?t = "s\<lparr>stack_slots := [StackValue v]\<rparr>"
  let ?vs = "[VRef Shared (Place (StackSlot 0) [])]"
  have b: "rep ?t F v n" by (rule rep_frame[OF a]) simp
  have c: "Option.bind (root_value ?t (StackSlot 0)) (project_value []) = Some v" by simp
  have d: "shared_in_shape n ?vs ?t" by (intro exI conjI; (rule refl | rule c | rule b))
  have e: "shared_scope_shape ?vs ?t" using d unfolding legal_iff by blast
  show ?thesis using d e by blast
 qed
 show "source_covered shared_scope_shape (interface shared_scope_shape shared_in_shape B E)"
  unfolding source_covered_def interface_def
  by (simp only: fn_spec.select_convs simp_thms) (meson total)
 show "target_covered shared_scope_shape (interface shared_scope_shape shared_in_shape B E)"
  unfolding target_covered_def fn_pre_def interface_def
  by (simp only: fn_spec.select_convs simp_thms) (unfold legal_iff, blast)
qed
end

text \<open>Check the declared least fixed point in both directions.
  For inclusion in the declared language, introduce the constructor
  fields and use the induction hypotheses. For its converse, generate
  one witness per datatype constructor and resolve by unification.\<close>
ML \<open>
structure TV_Recursive_Cover =
struct
open TV_Forward
fun derive ctxt defs goal =
 let
   val q=conclusion goal
   val dom=at 0 q
   val enc=at 1 q
   val T=domain_type (fastype_of enc)
   val (name,args)=dest_Type T
   val H=at 0 dom
   val mono=Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (@{term "mono :: (shape set \<Rightarrow> shape set) \<Rightarrow> bool"} $ H))
     (fn {context,...} => resolve_tac context @{thms monoI} 1 THEN Blast.blast_tac context 1)
   val real=TV_Exact_Copy.prove_on ctxt enc (fn y => @{term realizable} $ y)
     @{thms realize_ctor realize_box realize_bit} defs
   val x=Free("candidate",T)
   val p=HOLogic.mk_Trueprop (HOLogic.mk_mem (enc $ x,dom))
   val step= @{thm shape_step} OF [mono]
   val sound=Goal.prove ctxt ["candidate"] [] p (fn {context,...} =>
    let
      val ss=put_simpset HOL_basic_ss context addsimps (defs @ @{thms mem_Collect_eq})
      val rule=resolve_tac context
      fun intro i st = FIRST' [rule @{thms refl},assume_tac context,rule @{thms in_bit},
        rule @{thms disjI1} THEN' intro,rule @{thms disjI2} THEN' intro,
        rule @{thms exI} THEN' intro,rule @{thms conjI} THEN' intro THEN' intro] i st
    in Induct.induct_tac context true [[SOME (NONE,(x,false))]] [] [] NONE [] 1 THEN
       ALLGOALS (resolve_tac context [step] THEN' full_simp_tac ss THEN' intro) end)
   val ctrs= #ctrs (the (Ctr_Sugar.ctr_sugar_of ctxt name))
   fun construct (c as Const(_,ty)) =
    let
      val (_,params)=dest_Type (body_type ty)
      val c'=Term.subst_atomic_types (params ~~ args) c
      val xs=map_index (fn (j,U) => Free("field"^string_of_int j,U)) (binder_types (fastype_of c'))
      val e=HOLogic.mk_eq (enc $ list_comb(c',xs),enc $ Bound 0)
      val g=HOLogic.mk_Trueprop (HOLogic.exists_const T $ Abs("z",T,e))
      val witness=Goal.prove ctxt (map (fst o dest_Free) xs) [] g
          (fn {context,...} => resolve_tac context @{thms exI} 1 THEN resolve_tac context @{thms refl} 1)
    in Simplifier.simplify (put_simpset HOL_basic_ss ctxt addsimps defs) witness end
    | construct _ = raise Match
   val choices=map construct ctrs
 in Goal.prove ctxt [] [] goal (fn {context,...} =>
   let val ss=put_simpset HOL_basic_ss context addsimps (defs @ @{thms mem_Collect_eq value_in_range decode_bit})
   in resolve_tac context [@{thm every_shape} OF [mono]] 1 THEN
      resolve_tac context [real] 1 THEN resolve_tac context [sound] 1 THEN
      full_simp_tac ss 1 THEN ALLGOALS (REPEAT_ALL_NEW (eresolve_tac context @{thms disjE}))
      THEN ALLGOALS (fn i => (REPEAT_DETERM (eresolve_tac context @{thms exE conjE} i ORELSE hyp_subst_tac context i)
       THEN resolve_tac context choices i)) end) end

fun unary_cover ctxt goal =
 let
   val layouts=TV_Heap_Exit.layouts ctxt
   val inp=Named_Theorems.get ctxt \<^named_theorems>\<open>tv_entry_input\<close>
   val scope=TV_Forward.at 0 (TV_Forward.conclusion goal)
   val ds=case Term.head_of scope of Const(n,_) => (Proof_Context.get_thms ctxt (n ^ "_def") handle ERROR _ => []) | _ => []
   val unary=TV_Recursive_Entry.combine @{thms peano_layout.unary_owned peano_layout.unary_read} layouts
   fun expanded defs = Simplifier.simplify (put_simpset HOL_basic_ss ctxt addsimps defs)
   val ds=map (Drule.abs_def o Local_Defs.meta_rewrite_rule ctxt) (filter (fn th => Thm.nprems_of th=0) ds)
   val inp=map (Drule.abs_def o Local_Defs.meta_rewrite_rule ctxt) inp
   val rules=map (expanded ds) unary
 in Goal.prove ctxt [] [] goal (fn {context,...} =>
   simp_tac (put_simpset HOL_basic_ss context addsimps (inp @ ds)) 1 THEN resolve_tac context rules 1) end

fun cover facts ctxt goal =
 if null (TV_Heap_Exit.layouts ctxt) then
   TV_Task.prove_cover (@{thms owned_source owned_target final_covered extend_covered
       reads_source reads_target} @ facts) ctxt goal
 else unary_cover ctxt goal
end
\<close>
end
