theory TV_Reuse
imports TV_Preserve
begin

text \<open>Local, bounded resolution. Obtain calls are matched against their
  continuation before solving the resource obligations. Schematic parameters
  are determined by that match and by resolution with local ground facts.
  Resource premises use local ground facts, registered lemmas and the two
  empty-intersection identities on ground goals. Disabling tv_reuse_enabled
  leaves only the local ground facts for those premises.

  tv_keep solves a resource goal. tv_rec matches a single obtains rule or
  existential call, splitting conjunctions of postconditions. tv_invoke
  selects an implication such as an induction hypothesis, e.g. after
  reaches_weaken. All three methods require the selected subgoal to close.\<close>
named_theorems tv_keep_rules and tv_call_rules

ML \<open>
structure TV_Reuse =
struct
val enabled = Attrib.setup_config_bool \<^binding>\<open>tv_reuse_enabled\<close> (K true)
val depth = Attrib.setup_config_int \<^binding>\<open>tv_reuse_depth\<close> (K 3)
fun existential th =
  (case try HOLogic.dest_Trueprop (Thm.concl_of th) of
     SOME (Const (\<^const_name>\<open>Ex\<close>, _) $ _) => true
   | _ => false)
fun append_list ts = fold_rev (fn x => fn tail => x APPEND tail) ts no_tac
datatype mode = Obtain | Keep | Invoke
fun tactic mode ctxt i st =
 if Method.detect_closure_state st then Seq.empty else
 let
  val t = Timing.start ()
  val ctx = Proof_Context.facts_of ctxt
  val active = Config.get ctxt enabled
  val rules = if active then Named_Theorems.get ctxt \<^named_theorems>\<open>tv_keep_rules\<close>
    else []
  val seen = Unsynchronized.ref 0
  val checked = Unsynchronized.ref []
  fun check th = if member Thm.eq_thm (!checked) th then ()
    else (TV_Preserve.symbolic [Thm.transfer' ctxt th]; checked := th :: !checked)
  fun repeat_prems tac j 0 = all_tac
    | repeat_prems tac j n = tac j THEN (fn state => repeat_prems tac j (n-1) state)
  fun trace kind th state =
    (writeln ("REUSE_" ^ kind ^ "\t" ^ fst (Thm.get_name_hint th) ^ "\t" ^
      TV_Preserve.plain (Syntax.string_of_term ctxt (Thm.prop_of th))); state)
  fun step th j state =
    let val _ = seen := !seen + 1
        val _ = if !seen > 2048 then error "TV reuse resolution limit" else ()
    in Seq.map (fn x => (check th; x)) (resolve_tac ctxt [th] j state) end
  fun keep d = SUBGOAL (fn (p,j) =>
    let
     val local_ths = Facts.could_unify ctx (Logic.strip_assums_concl p)
       |> map fst |> filter TV_Preserve.usable |> distinct Thm.eq_thm_prop
     val from_fact = append_list (map (fn th => step th j) local_ths)
     val ground = if TV_Preserve.ground p then @{thms disjoint_empty} else []
     fun from_rule th = step th j THEN (fn x =>
        repeat_prems (keep (d-1)) j (Thm.nprems_of th) x)
    in from_fact APPEND (if d > 0 andalso active
       then append_list (map from_rule (ground @ rules)) else no_tac) end)
  val solve = keep (Config.get ctxt depth)
  val calls = Named_Theorems.get ctxt \<^named_theorems>\<open>tv_call_rules\<close>
  val local_rules = Facts.props ctx |> map (Thm.transfer' ctxt o fst)
    |> filter (fn th => Thm.nprems_of th > 0)
  fun is_hol th = can HOLogic.dest_Trueprop (Thm.concl_of th)
  val invoke_tac = SUBGOAL (fn (p,j) =>
    let
      val goal = Logic.strip_assums_concl p
      fun relevant th = is_hol th andalso Term.could_unify (Thm.concl_of th, goal)
      fun invoke th state = (step th j THEN repeat_prems solve j (Thm.nprems_of th)) state
           |> Seq.map (trace "INVOKE" th)
    in append_list (map invoke (filter relevant (local_rules @ calls))) end)
  fun obtain_tac j =
    let
     val cont = Proof_Context.get_thm ctxt "that"
     val _ = check cont
     val local_calls = filter existential local_rules
     fun follow raw state =
      let
       val ex = existential raw
       val th = if ex then raw RS @{thm exE} else raw
       val n = Thm.nprems_of th - 1
       val k = j+n
       val split = if ex then REPEAT_DETERM (eresolve_tac ctxt @{thms exE conjE} k) else all_tac
      in if n < 0 then Seq.empty else (step th j THEN split THEN
         (resolve_tac ctxt [cont] THEN_ALL_NEW Method.assm_tac ctxt) k THEN
         repeat_prems solve j n) state |> Seq.map (trace "OBTAIN" raw)
      end
    in append_list (map follow (distinct Thm.eq_thm_prop (local_calls @ calls))) end
  val (kind, tac) = case mode of Obtain => ("call", obtain_tac)
    | Keep => ("keep", solve) | Invoke => ("invoke", invoke_tac)
  fun compute () = Seq.pull (SOLVED' tac i st)
  val result = Timeout.apply (Time.fromSeconds 10) compute ()
  val _ = writeln (space_implode "\t" ["REUSE",kind,
    if active then "on" else "off", if is_some result then "closed" else "open",
    string_of_int (!seen), Time.toString (#elapsed (Timing.result t))])
  val _ = if is_some result then () else
    writeln ("REUSE_OPEN\t" ^ TV_Preserve.plain (Syntax.string_of_term ctxt (Thm.term_of (Thm.cprem_of st i))))
 in case result of NONE => Seq.empty | SOME (out,_) => Seq.single out end
fun method mode = Scan.succeed (fn ctxt => SIMPLE_METHOD' (tactic mode ctxt))
end
\<close>
method_setup tv_rec = \<open>TV_Reuse.method TV_Reuse.Obtain\<close>
method_setup tv_invoke = \<open>TV_Reuse.method TV_Reuse.Invoke\<close>
method_setup tv_keep = \<open>TV_Reuse.method TV_Reuse.Keep\<close>
end
