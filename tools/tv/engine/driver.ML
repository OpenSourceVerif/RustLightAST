(* This process has no input for saved proofs, intermediate assertions,
   schedules, induction hints or reference answers. *)
local
  open TV_Solver
  val check = TV_Goals.check
  val digest = TV_Goals.digest
  val dir = Path.explode (getenv "P6_WORK")
  val input = Path.explode (getenv "P6_INPUT")
  val src = TV_Goals.source (TV_Goals.one (input + Path.basic "context.tsv"))
  val thy = Theory.begin_theory ("Bindings",Position.none) [src,@{theory}]
  fun path suffix = Path.basic suffix
  fun write suffix = TV_Goals.output (dir + path suffix)

  fun sort_gaps ctxt t =
    let
      val theory = Proof_Context.theory_of ctxt
      fun bad (name,T) = not (Sign.typ_instance theory (T,Sign.the_const_constraint theory name))
    in Term.add_consts t [] |> filter bad |> map fst |> sort_distinct string_ord end

  fun store ctxt file prop =
    let
      val data = YXML.string_of_body (TV_Archive.encode prop)
      val p = dir + path file
      val _ = File.write p data
      val restored = TV_Archive.decode (YXML.parse_body (File.read p))
      val _ = check (prop aconv Thm.term_of (Thm.cterm_of ctxt restored)) "Certificate roundtrip"
    in digest data end

  fun stage k =
    let
      fun file suffix = path (k ^ "." ^ suffix)
      val (key,pkg) = (case TV_Goals.one (input + file "package") of
          [a,b] => (a,b) | _ => error "Invalid package")
      val (ge,def,files,context) = TV_Front.environment key pkg thy
      val ctxt = clean context
      val roster = TV_Goals.rows (input + file "results")
      val descriptions = TV_Goals.rows (input + file "entries")
      val links = TV_Front.inspect ctxt files (map (fn r => (nth r 3,nth r 4)) roster)
      fun read_entry ((row as ordinal::c::sha::target::profile::hashes,desc),quote) =
        let
          val _ = check (take 4 desc = take 4 row) "Mismatched source and target"
          val _ = check (digest (YXML.string_of_body (Term_XML.Encode.typ (Sign.the_const_type src c))) = sha)
            "Changed source type"
          val tags = if member (op =) ["ground","dynamic"] profile then "RTS" else "RTSAPMLDNJX"
          val decode = if profile = "ground" then Term_XML.Decode.term_raw else TV_Archive.decode
          fun load (tag,h) =
            let
              val raw = File.read (dir + file (ordinal ^ "." ^ tag ^ ".yxml"))
              val _ = check (digest raw = h) "Term checksum"
              val t = decode (YXML.parse_body raw)
              val cp = Thm.cterm_of ctxt t
              val _ = check (Thm.typ_of_cterm cp = propT andalso Thm.term_of cp aconv t
                andalso not (Term.is_schematic t)) "Malformed input"
            in (tag,(h,cp,sort_gaps ctxt t)) end
          val terms = map load (map str (String.explode tags) ~~ hashes)
          fun get tag = Thm.term_of (#2 (the (AList.lookup (op =) terms tag)))
          val r = view (get "R")
          val spec = List.last r
          val f = nth r (length r - 2)
          val _ = check (Term.is_Const (Term.head_of (Term.strip_abs_body f)) andalso
             fst (Term.dest_Const (Term.head_of (Term.strip_abs_body f))) = c) "Source mismatch"
          val scope = (if is_ground spec then @{term p4_calls} else @{term p4_scope}) $ at 0 spec
          val _ = check (forall (fn tag => eq_list (op aconv) (view (get tag),[scope,spec])) ["T","S"])
            "Mismatched scope"
          val ids = if nth desc 5 = "" then [] else space_explode "," (nth desc 5)
          val ts = map (fn n => Free ("rust_" ^ n,TV_Family.tyT)) ids
          val (adm,ready,call) = if profile="method" then TV_Family.method ge target (the_single ts)
             else TV_Family.entry ge target ts
          val _ = check (if profile="ground" then is_ground spec andalso hd r aconv ge
             andalso nth r 1 aconv (@{term p4_path} $ ge $ TV_Family.path target)
             else not (is_ground spec) andalso hd r aconv call) "Call path mismatch"
          val _ = if null ts then () else
            let
              val _ = check (bool (get "A") aconv adm andalso bool (get "P") aconv ready) "Admission mismatch"
              val types = TV_Family.variables (fastype_of (Term.head_of (Term.strip_abs_body f)))
              val reps = map2 (fn n => fn T => Free ("rep_" ^ n,T --> @{typ shape})) ids types
              val sealed = TV_Family.seal ts reps (map (bool o get) ["R","T","S","A","P","M"])
            in List.app (fn (n,t) => check (bool (get n) aconv t) ("Inconsistent family " ^ n)) sealed end
          val _ = write "bindings.tsv" [k,ordinal,c,sha,target,profile,key]
        in ((ordinal,c,profile,f,spec,quote),terms) end
        | read_entry _ = error "Invalid request"
      val input_rows = map read_entry ((roster ~~ descriptions) ~~ links)
      val holds = TV_Goals.rows (dir + path "holds.tsv")
      fun candidate (item as (i,_,_,_,_,_),terms) =
        if member (op =) holds [k,i] orelse exists (fn (_,(_,_,bad)) => not (null bad)) terms
        then NONE else Option.map (pair item) (TV_Compose.ready item)
      val eligible = map_filter candidate input_rows
      val batch = map (#1 o snd) eligible
      val certs = if null batch then [] else [TV_Front.link ctxt ge def batch]
      val origins = maps (fn cert => TV_Compose.facts (TV_Audit.boundary ctxt cert) batch) certs
      val table = Unsynchronized.ref (Termtab.empty : TV_Compose.fact Termtab.table)
      val solved = Unsynchronized.ref Symtab.empty
      fun attempt (job as ((item as (i,_,_,_,_,_),(_,types,e)),origin)) =
        let
          val events = Unsynchronized.ref []
          fun trace label st =
            (if label="align" orelse label="synthesize" then events := [] else ();
            events := (label,Thm.term_of (Thm.cprem_of st 1)) :: !events)
          val fact = TV_Compose.build ctxt ge (!table) trace origin item types e
          val summary = #summary fact
          val _ = TV_Audit.close ctxt (k ^ "." ^ i ^ ".contract") (Thm.prop_of summary) certs summary
          val _ = table := Termtab.update (#path origin,fact) (!table)
          val _ = solved := Symtab.update (i,(origin,fact)) (!solved)
          val pre = k ^ "." ^ i
          val token = store ctxt (pre ^ ".contract") (Thm.prop_of summary)
          val _ = write "contracts.tsv" [k,i,token,string_of_int (#cost fact)]
          fun save (j,(label,t)) =
            let val n = string_of_int j
            in write "steps.tsv" [k,i,n,label,store ctxt (pre ^ "." ^ n ^ ".step") t] end
        in List.app save (map_index I (rev (!events))); NONE end
        handle Outside "callee" => SOME job
             | Outside msg => (write "barriers.tsv" [k,i,msg]; NONE)
      fun schedule [] = ()
        | schedule jobs =
          let val pending = map_filter attempt jobs
          in if length pending < length jobs then schedule pending
             else List.app (fn (((i,_,_,_,_,_),_),_) => write "barriers.tsv" [k,i,"callee"]) pending end
      val _ = schedule (eligible ~~ origins)
      fun prove (item as (i,_,profile,_,spec,_),terms) =
        let
          val closed = Unsynchronized.ref []
          fun component (tag,(h,cp,gaps)) =
            let
              val filebase = space_implode "." [k,i,tag]
              val t = Thm.term_of cp
              val header = [k,i,profile,tag,h]
              fun record status reason n id =
                write "checked.tsv" (header @ [status,reason,string_of_int n,id])
              fun issue proofs neg (label,st) =
                let
                  val n = Thm.nprems_of st
                  val th = if n=0 then Goal.finish ctxt st else Goal.conclude st
                  val want = if neg then HOLogic.mk_Trueprop (HOLogic.mk_not (bool t)) else t
                  fun restore actual = Thm.transitive (Drule.beta_eta_conversion actual)
                    (Thm.symmetric (Drule.beta_eta_conversion (Thm.cterm_of ctxt want)))
                  val th = if Thm.concl_of th aconv want then th
                    else Conv.fconv_rule (Conv.concl_conv n restore) th
                  val _ = check (Thm.concl_of th aconv want andalso (not (null proofs) orelse null (Thm.hyps_of th))
                    andalso null (Thm.tpairs_of th) andalso (not neg orelse n=0)) ("Wrong goal " ^ filebase)
                  val result = if null proofs then (TV_Certificate.symbolic [th]; th)
                    else TV_Audit.close ctxt filebase want proofs th
                  val _ = if n=0 andalso not neg then
                     (check (TV_Certificate.closed result) "Open result"; closed := result :: !closed) else ()
                  val fingerprint = store ctxt (filebase ^ ".state") (Thm.prop_of th)
                in record (if n>0 then "partial" else if neg then "refuted" else "proved") label n fingerprint end
              val start = Goal.init cp
            in if not (null gaps) then record "invalid" (commas gaps) 1 "-"
               else case tag of
                 "R" =>
                  let fun fallback () = issue [] false (open_run ctxt profile (TV_Compose.measure ctxt item) start)
                  in case Symtab.lookup (!solved) i of
                      NONE => fallback ()
                    | SOME (origin,fact) =>
                      (issue certs false ("forward",TV_Compose.close ctxt origin fact start)
                       handle Outside msg => (write "barriers.tsv" [k,i,msg]; fallback ()))
                  end
               | "T" => issue [] false (target ctxt spec start)
               | "S" => (case negative ctxt cp of
                     SOME th => issue [] true ("unbounded_input",th)
                   | NONE => issue [] false (source ctxt start))
               | _ => record "pending" "family" 1 "-"
            end
          val _ = List.app component terms
        in if length (!closed) = 3 andalso length terms = 3 then
          let
            val joint = Conjunction.intr_balanced (rev (!closed))
            val want = Logic.mk_conjunction_balanced (map (fn (_,(_,cp,_)) => Thm.term_of cp) terms)
            val _ = check (TV_Certificate.closed joint andalso Thm.prop_of joint aconv want
              andalso not (member (op =) holds [k,i])) "Joint audit"
          in write "joint.tsv" [k,i,store ctxt (k ^ "." ^ i ^ ".joint") want] end
        else () end
    in List.app prove input_rows end
in
  val _ = List.app stage ["1","2"]
end
