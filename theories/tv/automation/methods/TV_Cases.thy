theory TV_Cases
imports "RustLight_TV_Direct.TV_Certificate"
begin
text \<open>Finite reconstruction of an induction matrix. The supplied clauses are
  already checked facts. Each application must close its local obligations with
  already available induction hypotheses or the supplied equation set.
  The partial method reports every residual and leaves it in the proof state.\<close>
ML \<open>
structure TV_Cases =
struct
fun plain s = s |> YXML.parse_body |> XML.content_of |> space_explode "\n" |> space_implode " "
fun shape t =
 let val args = snd (Term.strip_comb (HOLogic.dest_Trueprop (Logic.strip_assums_concl t)))
     fun name t = case Term.head_of t of Const (n,_) => Long_Name.base_name n | _ => "_"
 in commas (map name args) end
fun cases complete (rules,eqs) ctxt =
 let
  val _ = TV_Certificate.symbolic (Proof_Context.export ctxt (Proof_Context.init_global (Proof_Context.theory_of ctxt)) (rules @ eqs))
  val ss = put_simpset HOL_basic_ss ctxt addsimps (@{thms simp_thms} @ eqs)
  fun label r = fst (Thm.get_name_hint r)
  val detailed = Config.put show_types true (Config.put show_consts true ctxt)
  fun choose ct i =
   let fun trial r st =
       (SOLVED' (resolve_tac ctxt [r] THEN_ALL_NEW
          (assume_tac ctxt ORELSE' SOLVED' (simp_tac ss))) i st)
         |> Seq.map (fn next => (writeln (space_implode "\t" ["CASE",shape ct,label r]); next))
   in FIRST (map trial rules) end
  fun attempt i = SUBGOAL (fn (ct,j) => TRY (choose ct j)) i
  fun log st =
    let val left = Thm.prems_of st
        fun row t = writeln (space_implode "\t" ["RESIDUAL",shape t,
             string_of_int (Term.size_of_term t),commas (map label rules),plain (Syntax.string_of_term detailed t)])
        val _ = List.app row left
        val _ = writeln ("OPEN_CASES\t" ^ string_of_int (length left))
    in if complete andalso not (null left) then Seq.empty else Seq.single st end
 in ALLGOALS attempt THEN log end
fun search complete args ctxt = SIMPLE_METHOD (cases complete args ctxt)

(* Each registered induction rule determines the arity and type pattern.
   Only distinct free arguments at the end of the invariant are eligible.
   In particular, the hidden environment of a locale is never generalized. *)
fun inferred ctxt goal rule =
 let
  fun arguments t = snd (Term.strip_comb (HOLogic.dest_Trueprop (Logic.strip_assums_concl t)))
  val pattern = arguments (Thm.concl_of rule)
  val actual = arguments goal
  val n = length pattern
  val xs = drop (Int.max (0, length actual - n)) actual
  val legal = n > 0 andalso n <= length actual andalso forall is_Free xs andalso
     not (has_duplicates (op aconv) xs)
  val types = if legal then try (fold (Sign.typ_match (Proof_Context.theory_of ctxt))
      (map fastype_of pattern ~~ map fastype_of xs)) Vartab.empty else NONE
 in if is_some types then SOME xs else NONE end
 handle TERM _ => NONE | TYPE _ => NONE | Subscript => NONE

fun induct complete (inds,args) ctxt =
 let
  val _ = TV_Certificate.symbolic (Proof_Context.export ctxt
    (Proof_Context.init_global (Proof_Context.theory_of ctxt)) inds)
  fun start rule (goal,i) = case inferred ctxt goal rule of
     NONE => no_tac
   | SOME xs =>
      let val _ = writeln (space_implode "\t" ["INDUCTION",fst (Thm.get_name_hint rule),
                      commas (map (Syntax.string_of_term ctxt) xs)])
      in Induct.induct_tac ctxt true [map (fn x => SOME (NONE,(x,false))) xs] [] [] (SOME [rule]) [] i end
  val run = FIRST (map (fn r => SUBGOAL (start r) 1 THEN cases complete args ctxt) inds)
  fun bounded st =
   if Thm.nprems_of st <> 1 then Seq.empty else
    (case Timeout.apply (Time.fromSeconds 120) (fn () => Seq.pull (run st)) () of
       NONE => Seq.empty | SOME (answer,_) => Seq.single answer)
 in SIMPLE_METHOD bounded end

val parser = Attrib.thms --| Scan.lift Args.colon -- Attrib.thms
val induction = Attrib.thms --| Scan.lift Args.colon -- parser
end
\<close>
method_setup tv_cases = \<open>TV_Cases.parser >> TV_Cases.search true\<close>
method_setup tv_residuals = \<open>TV_Cases.parser >> TV_Cases.search false\<close>
method_setup tv_induct = \<open>TV_Cases.induction >> TV_Cases.induct true\<close>
method_setup tv_induct_gaps = \<open>TV_Cases.induction >> TV_Cases.induct false\<close>
end
