(* Deterministic combinators. A failed branch is discarded as a whole.
   In particular, a sufficient condition is never used for refutation. *)
structure TV_Solver =
struct
open TV_Forward
val base = Proof_Context.init_global @{theory}
fun clean ctxt = put_simpset (simpset_of base) ctxt
fun basic ctxt rules = put_simpset HOL_basic_ss ctxt addsimps rules
fun first tac st = Option.map fst (Seq.pull (tac st))
fun require_tac tac st = the (first tac st)
fun resolve ctxt th = resolve_tac ctxt [th] 1
fun intro ctxt rules st = require_tac (resolve_tac ctxt rules 1) st
fun rule_name th = Long_Name.base_name (fst (Thm.get_name_hint th))
fun bool t = HOLogic.dest_Trueprop t
fun view t = Term.strip_comb (bool t) |> snd
fun is_ground spec = head spec = "p4_spec"
fun apply f x = Envir.beta_norm (f $ x)
exception Outside of string

(* Synthesize the decoder from the actual HOL type and domain tree.
   The derived theorem still has to unify with the original encoding. *)
fun decoder T d =
  let fun inner x = decoder T (the_single (HOLogic.dest_list x))
  in case head d of
    "p4_bool" => @{thm tv_decode_bool}
  | "p4_exact" => @{thm tv_decode_unit}
  | "p4_box" => @{thm tv_decode_box} OF [decoder T (at 0 d)]
  | "p4_tuple" =>
      let val (A,B) = HOLogic.dest_prodT T
          val (u,v) = HOLogic.dest_list (at 0 d) |> double
      in @{thm tv_decode_pair} OF [decoder A u,decoder B v] end
  | "p4_ctor" => @{thm tv_decode_wrapper} OF [inner (at 3 d)]
  | "p4_big" => if T = @{typ nat} then @{thm tv_decode_big_nat}
      else if T = @{typ int} then @{thm tv_decode_big_int} else @{thm tv_decode_big_integer}
  | "p4_machine" => if T = @{typ nat} then @{thm tv_decode_u128}
      else if T = @{typ int} then @{thm tv_decode_signed} else @{thm tv_decode_signed_integer}
  | "lfp" => if T = @{typ nat}
      then @{thm tv_nat_decodes[unfolded tv_nat_domain_def tv_nat_rep_def]}
      else raise Outside "datatype"
  | _ => raise Outside (head d)
  end
and double [a,b] = (a,b) | double _ = raise Outside "pair"

fun arguments _ [] = @{thm tv_decode_args_nil}
  | arguments T [(_,d)] = @{thm tv_decode_args_one} OF [decoder T d]
  | arguments T ((_,d)::ds) =
    let val (A,B) = HOLogic.dest_prodT T
    in @{thm tv_decode_args_cons} OF [decoder A d,arguments B ds] end
fun params spec = map HOLogic.dest_prod (HOLogic.dest_list (at 0 spec))
fun target ctxt spec st =
  let
    val start = intro ctxt @{thms tv_target_ground tv_target_extended} st
    fun solve () =
      let
        val args = arguments (domain_type (fastype_of (at 1 spec))) (params spec)
        val call = if is_ground spec then @{thm tv_decode_calls} else @{thm tv_target_scope}
      in first (resolve ctxt (call OF [args]) THEN assume_tac ctxt 1) start end
  in case solve () handle Outside _ => NONE | TYPE _ => NONE | THM _ => NONE | Empty => NONE of
      SOME done => ("decode",done)
    | NONE => ("decode_inputs",start)
  end

val payload = @{thms tv_payload_bool tv_payload_unit tv_payload_pair tv_payload_wrapper
  tv_payload_big[THEN iffD2] tv_payload_machine[THEN iffD2]}
fun source ctxt st =
  let
    val start = intro ctxt @{thms tv_source_ground tv_source_extended} st
    val pack = resolve_tac ctxt (@{thms tv_place_ground tv_place_inputs tv_pack.intros} @ payload)
    val action = REPEAT_DETERM (pack 1 ORELSE SOLVED' (simp_tac ctxt) 1)
  in case first (action THEN COND Thm.no_prems all_tac no_tac) start of SOME done => ("pack",done)
    | NONE => ("place_inputs",start)
  end

fun negative ctxt cp =
  let val neg = Thm.cterm_of ctxt (HOLogic.mk_Trueprop (HOLogic.mk_not (bool (Thm.term_of cp))))
  in first (resolve_tac ctxt @{thms tv_machine_failure tv_unbounded_first} 1) (Goal.init neg) end

fun open_run ctxt profile measure st =
  let
    val induction = Option.map (fn m =>
        Drule.infer_instantiate ctxt [(("measure'",0),Thm.cterm_of ctxt m)] @{thm tv_smaller}) measure
    val initial = intro ctxt (the_list induction @ @{thms tv_groundI tv_extendedI}) st
    val tag = if is_some measure then "induction"
              else case profile of "method" => "dispatch" | "generic" => "instantiation"
                | "dynamic" => "extended_body" | _ => "body"
  in (tag,intro ctxt @{thms tv_open_entry tv_open_ground tv_dispatched_call} initial) end
end
