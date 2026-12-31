theory TV_Forward_Method
imports TV_Forward TV_Owned_Exit
begin

context peano_layout
begin
lemma n_boxed_ctor:
 assumes "function_context g (adt @ [suc]) = None"
   "prepare_call g (adt @ [suc]) [] = None"
   "map_of (const_table g) (adt @ [suc]) = None"
   "map_of (ctor_table g) (adt @ [suc]) = Some (adt,FTuple [field])"
   "owned g fr (callee_memory u (adt @ [suc])) e rep s x F n reuse ts 0 m"
 shows "owned g fr u (Expr (ECall (Expr (EPath (PathRef raw (Some (adt @ [suc]))) [])
     (Some ft)) [] [Expr (EBoxNew bp e) (Some bt)]) (Some nt)) rep s x F n reuse ts 0 (Suc m)"
 by (rule n_ctor[OF assms(1-4)], rule n_box, rule assms(5))
end

ML \<open>
structure TV_Owned_Method =
struct
open TV_Forward
fun conjuncts th =
  if head (HOLogic.dest_Trueprop (Thm.concl_of th)) = "conj"
  then (th RS @{thm conjunct1}) :: conjuncts (th RS @{thm conjunct2})
  else [th]
fun tactic mode pack (((prefix,prep),layout),defs) ctxt =
 let
  val facts = conjuncts layout
  val ss = put_simpset HOL_basic_ss ctxt addsimps (@{thms moves_by_type.simps copies_value.simps simp_thms} @ facts)
  fun fact name = Proof_Context.get_thm ctxt (prefix ^ "." ^ name)
  fun rule t = resolve_tac ctxt [t]
  fun solve i = FIRST' [assume_tac ctxt,resolve_tac ctxt facts,SOLVED' (simp_tac ss)] i
  fun walk paired path depth = SUBGOAL (fn (goal,i) =>
   if depth > 120 then no_tac else
   let
    val c = conclusion goal
    val args = fields c
    val e = nth args (length args - 10)
    val kind = head (at 0 e)
    val src = if paired then SOME (List.last args) else NONE
    fun node name sides child st =
     let
      val raw = fact name
      val th = Local_Defs.unfold ctxt @{thms append.simps SYM_CLONE_def zero_ast_index_def} raw
      val sub = case child of NONE => all_tac | SOME suffix => walk paired (path ^ suffix) (depth+1) i
     in (rule th i THEN EVERY (replicate sides (solve i)) THEN sub) st |> Seq.map (fn result =>
       (trace mode ctxt path goal (case src of NONE => "-" | SOME x => show ctxt goal x)
         kind raw; result)) end
   in case kind of
       "ECall" =>
         if paired andalso head (the src) <> "Suc" then
           rule (fact "owned_convert") i THEN walk false path (depth+1) i THEN solve i
         else if pack then node "n_boxed_ctor" 4 (SOME ".arg0.box")
         else node "n_ctor" 4 (SOME ".arg0")
     | "EBoxNew" => node "n_box" 0 (SOME ".box")
     | "EMethod" => node "n_clone" 2 NONE
     | "EVar" => node "n_move" 3 NONE
     | _ => no_tac
   end)
  fun expr i = case mode of
    Pair => walk true "body" 0 i
  | Target => rule (fact "owned_convert") i THEN walk false "body" 0 i THEN solve i
 in fn i => rule (fact "unary_entry") i THEN
    simp_tac (put_simpset HOL_basic_ss ctxt addsimps defs) i THEN
    rule (fact "unary_call" OF [prep]) i THEN assume_tac ctxt i THEN expr i
 end
val parser = Scan.lift Parse.name -- Attrib.thm -- Attrib.thm -- Attrib.thms
fun method mode pack args ctxt = SIMPLE_METHOD' (measured (if pack then "Pack" else tag mode) ctxt (tactic mode pack args ctxt))
end
\<close>
method_setup tv_owned_target = \<open>TV_Owned_Method.parser >> TV_Owned_Method.method TV_Forward.Target false\<close>
method_setup tv_owned_pair = \<open>TV_Owned_Method.parser >> TV_Owned_Method.method TV_Forward.Pair false\<close>
method_setup tv_owned_pack = \<open>TV_Owned_Method.parser >> TV_Owned_Method.method TV_Forward.Pair true\<close>
end
