(* Export a deterministic inventory of the checked parent, before any
   source problem, fixture, or development proof has been imported. *)
structure TV_Library_Audit =
struct

val thy = Thy_Info.get_theory "RustLight_TV_Library.TV_Library"
val ctxt = Proof_Context.init_global thy |> Config.put show_types true |> Config.put show_sorts true
val lookup = Global_Theory.lookup_thm_id thy
val groups = [
  @{named_theorems tv_refinement_rules}, @{named_theorems tv_target_rules},
  @{named_theorems tv_source_rules}, @{named_theorems tv_representation_rules},
  @{named_theorems tv_datatype_rules}, @{named_theorems tv_memory_rules},
  @{named_theorems tv_ownership_rules}, @{named_theorems tv_arithmetic_rules},
  @{named_theorems tv_induction_rules}, @{named_theorems tv_call_rules},
  @{named_theorems tv_family_rules}, @{named_theorems tv_coverage_rules}]

fun check facts =
  if null facts then error "Empty collection"
  else if exists (not o null o Thm.hyps_of) facts then error "Undischarged hypothesis"
  else if exists (not o null o Thm.tpairs_of) facts then error "Pending unification"
  else if exists (not o null o Thm.extra_shyps) facts then error "Hidden sort hypothesis"
  else if Thm_Deps.has_skip_proof facts then error "Skipped proof"
  else if not (null (Thm_Deps.all_oracles facts)) then error "Oracle in a library proof"
  else ()

fun collect name =
  let
    val facts = Named_Theorems.get ctxt name
    val _ = check facts
  in map (pair (Long_Name.base_name name)) facts end

val entries = maps collect groups
val _ = writeln ("TV library checks passed for " ^ string_of_int (length entries) ^ " rules")

(* Stop at the first globally named dependencies, expanding the exported
   theorem itself and anonymous proof nodes. Preserve indices of fact lists. *)
fun parents self th =
  let
    fun visit (i,node) (state as (seen,names)) =
      if Inttab.defined seen i then state
      else
        let
          val seen' = Inttab.update (i,()) seen
          val label = Option.map fst (lookup (Proofterm.thm_id (i,node)))
        in
          case label of
            SOME name => if self <> name then (seen',Thm_Name.print name :: names)
              else fold visit (Proofterm.thm_node_thms node) (seen',names)
          | NONE => fold visit (Proofterm.thm_node_thms node) (seen',names)
        end
  in fold visit (Thm.thm_deps (Thm.transfer thy th)) (Inttab.empty,[])
     |> snd |> sort_distinct string_ord end

fun plain t = Syntax.string_of_term ctxt t |> YXML.parse_body |> XML.content_of
  |> String.tokens Char.isSpace |> space_implode " "
fun encode t = SHA1.rep (SHA1.digest (YXML.string_of_body (Term_XML.Encode.term_raw t)))

fun item (group,th) =
  let
    val name = Thm.get_name_hint th
    val _ = if fst name = "??.unknown" then error "Anonymous library fact" else ()
    val deps = parents name th
  in space_implode "\t" [group,Thm_Name.print name,encode (Thm.prop_of th),
    string_of_int (Thm.nprems_of th),plain (Thm.prop_of th),commas deps] end

(* Include the theories in the full proof graph, even under anonymous
   nodes or further named theorems. The parent must be fixture-free. *)
fun origins () =
  let
    fun visit (i,node) (state as (seen,names)) =
      if Inttab.defined seen i then state
      else fold visit (Proofterm.thm_node_thms node)
        (Inttab.update (i,()) seen,Symtab.update (Proofterm.thm_node_theory_name node,()) names)
    val roots = maps (Thm.thm_deps o Thm.transfer thy o snd) entries
  in fold visit roots (Inttab.empty,Symtab.empty) |> snd |> Symtab.keys end

val theories = origins ()
val _ = if exists (String.isSubstring "_Tests.") theories
          then error "Test session in library dependency graph" else ()

fun write path =
  (File.write (Path.ext "origins" path) (cat_lines theories ^ "\n");
   File.write path (cat_lines ("collection\tfact\tterm_sha1\tpremises\tproposition\tdependencies" ::
    sort_strings (map item entries)) ^ "\n"))

end
