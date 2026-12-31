theory TV_Preserve
imports "RustLight_TV_Direct.TV_Certificate"
begin

text \<open>Forward chaining over concrete local facts. Only the supplied Horn clauses
are considered. A ground side condition may use the two empty-set identities.
The algorithm never instantiates a missing effect, footprint or heap by guessing.
The call variant consumes the resulting facts with a checked obtains rule.\<close>

lemma disjoint_empty: "A \<inter> {} = {}" "{} \<inter> A = {}" by simp_all

ML \<open>
structure TV_Preserve =
struct
val enabled = Attrib.setup_config_bool \<^binding>\<open>tv_preserve_enabled\<close> (K true)
val max_facts = 96
val max_rounds = 3
fun plain s = s |> YXML.parse_body |> XML.content_of |> space_explode "\n" |> space_implode " "
fun ground t = null (Term.add_vars t [])
fun usable th = can HOLogic.dest_Trueprop (Thm.prop_of th) andalso ground (Thm.prop_of th) andalso null (Thm.tpairs_of th)
fun symbolic ths = TV_Certificate.require
 (null (Thm_Deps.all_oracles ths) andalso not (Thm_Deps.has_skip_proof ths))
 "unsupported oracle in frame input"
fun closure ctxt rules initial =
 let
  val ss = put_simpset HOL_basic_ss ctxt addsimps @{thms disjoint_empty}
  fun discharge p =
    if not (ground (Thm.term_of p)) then []
    else (case Seq.pull (SOLVED' (simp_tac ss) 1 (Goal.init p)) of
      NONE => [] | SOME (st,_) => [Goal.finish ctxt st])
  fun insert_fact depth rule th known =
    if not (usable th) orelse member Thm.eq_thm_prop known th then known
    else if length known >= max_facts then error "TV frame fact budget exceeded"
    else
      (writeln (space_implode "\t" ["FRAME",string_of_int depth,fst (Thm.get_name_hint rule),
        plain (Syntax.string_of_term ctxt (Thm.prop_of th))]); known @ [th])
  fun round depth facts =
   let
    fun apply_rule rule =
     let
      fun expand r acc =
        if Thm.nprems_of r = 0 then insert_fact depth rule r acc
        else
         let
          val p = Thm.cprem_of r 1
          fun use f tab = (case try (fn x => r OF [x]) f of
              NONE => tab | SOME r' => expand r' tab)
         in fold use (facts @ discharge p) acc end
     in expand rule end
    val next = fold apply_rule rules facts
   in if length facts = length next orelse depth >= max_rounds then next
      else round (depth+1) next end
  val seeds = distinct Thm.eq_thm_prop (filter usable initial)
  val _ = if length seeds > max_facts then error "TV frame seed budget exceeded" else ()
 in round 1 seeds end

fun tactic calls rules facts ctxt i st =
 if Method.detect_closure_state st then Seq.empty else
 let
  fun compute () =
   let
    val _ = symbolic (rules @ facts @ maps (fn (x,y) => [x,y]) (the_list calls))
    val pool = if Config.get ctxt enabled then closure ctxt rules facts
      else distinct Thm.eq_thm_prop (filter usable facts)
    fun record used out =
      let fun log th = writeln ("FRAME_USED\t" ^ plain (Syntax.string_of_term ctxt (Thm.prop_of th)))
      in List.app log (rev used); Seq.single out end
    fun pick j next =
      fold_rev (fn th => fn rest => (resolve_tac ctxt [th] j THEN next th) APPEND rest) pool no_tac
    fun known j = pick j (fn th => record [th])
    (* Match the callee preconditions before the continuation. For a run
       with an arbitrary fuel parameter, a premise is itself a rule. *)
    fun follow call cont j =
      let
        val n = Thm.nprems_of call
        fun premises 0 used =
              (resolve_tac ctxt [cont] THEN_ALL_NEW Method.assm_tac ctxt) j THEN record used
          | premises k used = pick j (fn th => fn state => premises (k-1) (th::used) state)
      in if n < 1 then no_tac else resolve_tac ctxt [call] j THEN premises (n-1) [] end
    val solve = (case calls of NONE => known
      | SOME (call,cont) => follow call cont)
   in Seq.pull (SOLVED' solve i st) end
  val t = Timing.start ()
  val result = Timeout.apply (Time.fromSeconds 120) compute ()
  val _ = writeln (space_implode "\t" ["FRAME_RESULT",if is_some result then "closed" else "unresolved",
    Time.toString (#elapsed (Timing.result t)),
    case calls of NONE => "carry" | SOME (th,_) => fst (Thm.get_name_hint th)])
  val _ = if is_some result then () else
    writeln ("FRAME_OPEN\t" ^ plain (Syntax.string_of_term ctxt (Thm.term_of (Thm.cprem_of st i))))
 in case result of NONE => Seq.empty | SOME (out,_) => Seq.single out end
val clauses = Attrib.thms --| Scan.lift Args.colon -- Attrib.thms
fun method calls (rules,facts) ctxt = SIMPLE_METHOD' (tactic calls rules facts ctxt)
end
\<close>
method_setup tv_carry = \<open>TV_Preserve.clauses >> TV_Preserve.method NONE\<close>
method_setup tv_follow = \<open>
  Attrib.thm -- Attrib.thm --| Scan.lift Args.colon -- TV_Preserve.clauses >>
  (fn (calls,args) => TV_Preserve.method (SOME calls) args)\<close>
end
