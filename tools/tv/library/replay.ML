(* Load from a test heap. The archived obligations stay open. Only the
   theorem collections in the clean parent are eligible for resolution. *)
local
  val library = Thy_Info.get_theory "P5Replay.TV_Replay"
  val base = Proof_Context.init_global library
  val lookup = Named_Theorems.get base
  val rules =
    [("R",lookup @{named_theorems tv_refinement_rules}),
     ("T",lookup @{named_theorems tv_target_rules}),
     ("S",lookup @{named_theorems tv_source_rules})]

  fun apply_first ctxt cp tag =
    let
      val goal = Goal.init cp
      val candidates = the (AList.lookup (op =) rules tag)
      fun attempt rule =
        (case Seq.pull (resolve_tac ctxt [rule] 1 goal) of
           NONE => NONE
         | SOME (st,_) => SOME (rule,st))
      val (rule,st) = (case get_first attempt candidates of
          NONE => error ("No entry rule for " ^ tag)
        | SOME pair => pair)
      val _ = TV_Goals.check (Thm.nprems_of st > 0 andalso
        Thm.concl_of st aconv Thm.concl_of goal andalso null (Thm.hyps_of st))
        ("Changed or discharged goal " ^ tag)
    in [Thm_Name.print (Thm.get_name_hint rule),string_of_int (Thm.nprems_of st)] end

  (* Certified raw terms may still violate a declared sort. Check
     declaration constraints, including those inside sealed families.
     Never manufacture class instances or remove the offending entry. *)
  fun sort_gaps ctxt t =
    let
      val thy = Proof_Context.theory_of ctxt
      fun bad (name,T) =
        not (Sign.typ_instance thy (T,Sign.the_const_constraint thy name))
    in Term.add_consts t [] |> filter bad |> map fst |> sort_distinct string_ord end

  val dir = Path.explode (getenv "P5_WORK")
  val input = Path.explode (getenv "P5_INPUT")
  val src = TV_Goals.source (TV_Goals.one (input + Path.basic "context.tsv"))
  val thy = Theory.begin_theory ("Bindings",Position.none) [src,library]

  fun stage k =
    let
      fun file suffix = Path.basic (k ^ "." ^ suffix)
      val (key,pkg) = (case TV_Goals.one (input + file "package") of
          [a,b] => (a,b) | _ => error "Invalid package")
      val (_,ctxt) = TV_Goals.define_env key pkg thy
      fun entry (ordinal::_::_::_::profile::hashes) =
        let
          val tags = if member (op =) ["ground","dynamic"] profile then "RTS" else "RTSAPMLDNJX"
          val decode = if profile = "ground" then Term_XML.Decode.term_raw else TV_Archive.decode
          fun certify (tag,digest) =
            let
              val data = File.read (dir + file (ordinal ^ "." ^ tag ^ ".yxml"))
              val _ = TV_Goals.check (TV_Goals.digest data = digest) "Term digest mismatch"
              val t = decode (YXML.parse_body data)
              val cp = Thm.cterm_of ctxt t
              val _ = TV_Goals.check (Thm.typ_of_cterm cp = propT andalso
                Thm.term_of cp aconv t andalso not (Term.is_schematic t)) "Invalid proposition"
              val gaps = sort_gaps ctxt t
              val result = if not (null gaps) then ["sort_boundary",space_implode "," gaps]
                else if AList.defined (op =) rules tag
                then apply_first ctxt cp tag else ["-","-"]
            in TV_Goals.output (dir + Path.basic "checked.tsv")
              ([k,ordinal,profile,tag,digest] @ result) end
        in List.app certify ((map str (String.explode tags)) ~~ hashes) end
        | entry _ = error "Invalid goal index"
    in List.app entry (TV_Goals.rows (input + file "results")) end
in
  val _ = List.app stage ["1","2"]
end
