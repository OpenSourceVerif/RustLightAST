theory TV_Forward
  imports TV_Forward_Bool
begin

ML \<open>
structure TV_Forward =
struct
datatype mode = Target | Pair
fun tag Target = "Target" | tag Pair = "Pair"
fun head t = case Term.head_of t of Const (n,_) => Long_Name.base_name n | _ => "_"
fun fields t = snd (Term.strip_comb t)
fun at n t = nth (fields t) n
fun conclusion t = HOLogic.dest_Trueprop (Logic.strip_assums_concl t)
fun show ctxt goal t =
  let val ps = Logic.strip_params goal |> map Free |> rev
  in Syntax.string_of_term ctxt (Term.subst_bounds (ps,t))
     |> YXML.parse_body |> XML.content_of |> space_explode "\n" |> space_implode " " end
fun trace mode ctxt path goal src dst rule =
  writeln (space_implode "\t" ["TV_STEP",tag mode,path,src,dst,fst (Thm.get_name_hint rule),
    string_of_int (Term.size_of_term goal)])

fun scalar_side ctxt =
 let
  val calc = ctxt addsimps @{thms bind_args_def bind_value_def commit_bindings_def
      read_or_move_def move_place_def read_place_def alloc_slot_def bind_v_def pure_v_def
      emit_def nth_append list_update_append empty_frame_def}
 in SOLVED' (simp_tac calc) end

fun walk mode ctxt =
 let
  val side = scalar_side ctxt
  fun rule th = resolve_tac ctxt [th]
  val clone = @{thm b_clone[unfolded SYM_CLONE_def zero_ast_index_def]}
  fun descend paired path depth = SUBGOAL (fn (goal,i) =>
    if depth > 120 then no_tac else
    let
      val c = conclusion goal
      val e = at 3 c
      val kind = at 0 e
      val key = head kind
      val opkey = if member (op =) ["EBinOp","EUnOp"] key then head (at 0 kind) else key
      val src = if paired then SOME (at 4 c) else NONE
      fun compatible k = case src of NONE => true | SOME x => head x = k
      fun child n = descend paired (path ^ "." ^ string_of_int n) (depth+1) i
      fun use th steps st =
        (rule th i THEN EVERY steps) st |> Seq.map (fn next =>
          (trace mode ctxt path goal (case src of NONE => "-" | SOME x => show ctxt goal x)
            opkey (if opkey = "EMethod" then @{thm b_clone} else th); next))
      fun sync k th ns =
        if compatible k then use th (map child ns)
        else if paired then rule @{thm b_convert} i THEN descend false path (depth+1) i
             THEN SOLVED' (simp_tac ctxt ORELSE' blast_tac ctxt) i
        else no_tac
    in case opkey of
         "EVar" => use @{thm b_copy} [side i,side i]
       | "EMethod" => use clone [side i,side i]
       | "EBlock" => use @{thm b_block} [child 0]
       | "ELit" => use @{thm b_lit} []
       | "OpNot" => sync "Not" @{thm b_not} [0]
       | "OpAnd" => sync "conj" @{thm b_and} [0,1]
       | "OpOr" => sync "disj" @{thm b_or} [0,1]
       | "EIf" => sync "If" @{thm b_if} [0,1,2]
       | _ => no_tac
    end)
 in descend end

fun bool_tac mode prep defs ctxt =
 let
  val base = put_simpset HOL_basic_ss ctxt addsimps (@{thms split_paired_all prod.case} @ defs)
  val clean = ctxt addsimps @{thms cleanup_from_def retire_from_def numeral_eq_Suc}
  val side = scalar_side ctxt
  val descend = walk mode ctxt
  fun rule th = resolve_tac ctxt [th]
  fun body i = (case mode of
     Pair => descend true "body" 0 i
   | Target => rule @{thm b_convert} i THEN descend false "body" 0 i THEN SOLVED' (simp_tac ctxt) i)
 in fn i =>
    rule @{thm scalar_entry} i THEN simp_tac base i THEN
    rule (@{thm scalar_call} OF [prep]) i THEN
    rule @{thm exec_shift} i THEN rule @{thm execI_all} i THEN side i THEN
    body i THEN SOLVED' (simp_tac clean) i
 end
fun measured label ctxt tac i st =
 if i > Thm.nprems_of st then Seq.empty else
 let
   val t0 = Timing.start ()
   val goal = Thm.term_of (Thm.cprem_of st i)
   val answer = Timeout.apply (Time.fromSeconds 120) (fn () => Seq.pull (tac i st)) ()
   val cost = Timing.result t0
   val _ = writeln (space_implode "\t" ["TV_COST",label,Time.toString (#elapsed cost),
     Time.toString (#cpu cost), Time.toString (#gc cost),
     if is_some answer then "built" else "unresolved",show ctxt goal goal])
 in case answer of NONE => Seq.empty | SOME (result,_) => Seq.single result end
fun method mode (prep,defs) ctxt =
  SIMPLE_METHOD' (measured (tag mode) ctxt (bool_tac mode prep defs ctxt))
val parser = Attrib.thm -- Attrib.thms
end
\<close>
method_setup tv_target = \<open>TV_Forward.parser >> TV_Forward.method TV_Forward.Target\<close>
method_setup tv_pair = \<open>TV_Forward.parser >> TV_Forward.method TV_Forward.Pair\<close>
end
