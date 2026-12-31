(* Keep the original P4 definition. Return its definitional equation
   so that only the closed elaboration test needs computation. *)
structure TV_Front =
struct
open TV_Goals

fun public thy raw = Pattern.rewrite_term thy
  [Logic.dest_equals (Thm.prop_of @{thm Word_eq_word_of_int[THEN eq_reflection]})] [] raw

fun environment key pkg thy =
  let
    val octets = Rustlight_Import.octets
    val files = Rustlight_Import.inputs (Path.explode pkg)
       |> map (fn (ps,f) => (map octets ps,octets (File.read f)))
    val rhs = @{term build_genv} $ public thy (the (import files))
    val name = Binding.name ("library_" ^ String.translate (fn #"-" => "_" | c => String.str c) key)
    val ((ge,(_,eq)),ctxt) = Local_Theory.define ((name,NoSyn),((Binding.empty,[]),rhs))
      (Named_Target.theory_init thy)
    val ((global,def),extended) = Local_Theory.exit_result_global
      (fn phi => fn (v,th) => (Morphism.term phi v,Morphism.thm phi th)) ((ge,eq),ctxt)
    val _ = check (null (Term.add_frees (Thm.prop_of def) [])) "Open library definition"
  in (global,def,files,Proof_Context.init_global extended) end

fun request (target,profile) =
  (case profile of "generic" => 1 | "method" => 2 | _ => 3,
   map Rustlight_Import.octets (TV_Family.segments target))

fun inspect ctxt files entries =
  let
    val qs = map request entries
    val results = the (TV_Static.inspect files qs)
    fun convert (((wanted,_),(target,_)),(code,answer)) =
      if code <> wanted then error ("Unresolved " ^ target)
      else Option.map (fn t => HOLogic.mk_prod (path target,public (Proof_Context.theory_of ctxt) t)) answer
  in map convert ((qs ~~ entries) ~~ results) end

fun link ctxt ge def rows =
  let
    val data = HOLogic.mk_list @{typ tv_item} rows
    val goal = HOLogic.mk_Trueprop (@{term tv_links} $ ge $ data)
    val proof = Goal.prove ctxt [] [] goal (fn {context,...} =>
       CONVERSION (Conv.arg_conv (Conv.fun_conv (Conv.arg_conv (Conv.rewr_conv def)))) 1 THEN
       CONVERSION (Simplifier.rewrite (put_simpset HOL_basic_ss context addsimps @{thms one_integer_code})) 1 THEN
       CONVERSION (TV_Static.check context) 1 THEN resolve_tac context [@{thm TrueI}] 1)
    val _ = check (Thm.prop_of proof aconv goal) "Changed link"

    val proof = Thm.close_derivation Position.none proof
  in proof end
end

(* Static computation is permitted only at this exact, closed TV link.
   Abstract the link by a hypothesis during symbolic proof construction.
   Discharge it here and require that nothing else has been assumed. *)
structure TV_Audit =
struct
val check = TV_Goals.check
fun boundary ctxt cert =
  let
    val goal = Thm.prop_of cert
    val _ = check (TV_Certificate.closed cert andalso
      not (Term.is_open goal) andalso null (Term.add_frees goal []) andalso not (Term.is_schematic goal)
      andalso fst (Term.dest_Const (Term.head_of (HOLogic.dest_Trueprop goal))) = @{const_name tv_links})
      "Wrong static boundary"
    val _ = check (forall (fn ((n,_),_) => n="Code_Generator.holds") (Thm_Deps.all_oracles [cert]))
      "Unexpected elaboration oracle"
  in Thm.assume (Thm.cterm_of ctxt goal) end

fun close ctxt label expected [cert] th =
  let
    val cp = Thm.cprop_of cert
    val _ = check (Thm.prop_of th aconv expected andalso null (Thm.tpairs_of th) andalso
      eq_list (op aconv) (Thm.hyps_of th,[Thm.term_of cp]) andalso null (Thm_Deps.all_oracles [th]))
      ("Unaudited symbolic step " ^ label)
    val result = Thm.implies_elim (Thm.implies_intr cp th) cert
    val _ = check (TV_Certificate.closed result andalso Thm.prop_of result aconv expected)
        ("Open certificate " ^ label)
    val _ = writeln ("AUDIT " ^ label)
  in result end
  | close _ _ _ _ _ = error "Expected one elaboration certificate"
end
