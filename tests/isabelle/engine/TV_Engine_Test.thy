theory TV_Engine_Test
  imports RustLight_TV_Engine.TV_Engine
begin

ML_file "../../../tools/tv/goals/archive.ML"
ML_file "../../../tools/tv/goals/family.ML"
ML_file "../../../tools/tv/goals/goals.ML"
ML_file "../../../tools/tv/engine/frontend.ML"
ML_file "../../../tools/tv/engine/solver.ML"
ML_file "../../../tools/tv/engine/compose.ML"

lemma mixed_failure:
  "\<not> source_covered (p4_calls [(True,p4_machine U128),(False,p4_bool)])
    (p4_spec [(True,p4_machine U128),(False,p4_bool)]
      (\<lambda>z. [(True,p4_exact (VInt U128 (int (fst z)))),(False,p4_exact (VBool (snd z)))])
      result out)"
  by (rule tv_unbounded_first)

ML \<open>
local
  open TV_Solver
  val ctxt = @{context}
  fun demand b = if b then () else error "Engine regression"
  val bytes = Rustlight_Import.octets
  val files = [([],bytes "pub mod flags { pub fn flip(b: bool) -> bool { !b } }")]
  val query = TV_Front.request ("flags::flip","ground")
  val wrong = (3,[bytes "flags::flip"])
  val answer = TV_Static.inspect files [query,wrong,TV_Front.request ("flags::no_such_fn","ground")]
  val _ = demand (case answer of SOME [(3,SOME _),(0,NONE),(0,NONE)] => true | _ => false)
  val _ = demand (not (can (TV_Audit.boundary ctxt) @{thm TrueI}))
  val _ = demand (not (can TV_Certificate.symbolic [Thm.assume @{cprop True}]))
  val _ = demand (not (can (TV_Audit.close ctxt "missing" @{prop True} []) @{thm TrueI}))
  val spec = @{term "p4_spec [(True,p4_bool),(False,p4_exact VUnit)]
        (\<lambda>z. [(True,p4_exact (VBool (fst z))),(False,p4_exact VUnit)])
        p4_bool (\<lambda>y. p4_exact (VBool (y::bool))) :: (bool \<times> unit,bool) fn_spec"}
  val scope = @{term p4_calls} $ at 0 spec
  val target_prop = @{term "target_covered :: call_scope \<Rightarrow> (bool \<times> unit,bool) fn_spec \<Rightarrow> bool"}
  val source_prop = @{term "source_covered :: call_scope \<Rightarrow> (bool \<times> unit,bool) fn_spec \<Rightarrow> bool"}
  fun input t = Goal.init (Thm.cterm_of ctxt (HOLogic.mk_Trueprop (t $ scope $ spec)))
  val t = Goal.finish ctxt (#2 (target ctxt spec (input target_prop)))
  val s = Goal.finish ctxt (#2 (source ctxt (input source_prop)))
  val _ = TV_Certificate.symbolic [t,s,@{thm mixed_failure},@{thm forward_body},
     @{thm forward_aligned},@{thm forward_callee},@{thm tv_smaller},@{thm tv_summary_entry}]
  val _ = demand (is_none (negative ctxt (Thm.cprop_of s)))
  val _ = demand (not (can (TV_Compose.lookup Termtab.empty)
      @{term "ECall (Expr (EPath (PathRef [] (Some [])) []) None) [] []"}))
in end
\<close>

end
