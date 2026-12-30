(* The original HOL inventory was expanded into explicit named batches.
   Replay the exact root list, including roots with no independent function. *)
local
  val dir = Path.explode (getenv "P4_WORK")
  fun collect line =
    (case space_explode "\t" line of
      [id, context, roots, original] =>
      let
        val thy = Thy_Info.get_theory context
        val names = File.read_lines (Path.explode roots)
        val (files,ids) = Code_Target.produce_code (Proof_Context.init_global thy)
          false names "Rust" "HolP1" NONE []
        fun same (parts,bytes) =
          let val p = Path.explode original + Path.make parts
          in if File.read p = Bytes.content bytes then ()
             else error ("Non-reproducible export " ^ Path.print p) end
        val _ = List.app same files
        val trace = getenv "P4_NAMES"
        val _ = if trace = "" then () else
          let val tmp = Path.explode trace
          in File.write (dir + Path.basic (id ^ ".symbols")) (File.read tmp);
             File.write tmp "" end
        fun row c t = the_default "" t ^ "\t" ^ p4_source thy c
      in File.write (dir + Path.basic (id ^ ".tsv")) (implode (map2 row names ids)) end
    | _ => error "Expected HOL batch and source context")
in
  val _ = List.app collect (File.read_lines (dir + Path.basic "jobs.tsv"))
end;
