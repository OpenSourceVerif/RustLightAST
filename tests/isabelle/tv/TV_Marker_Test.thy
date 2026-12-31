theory TV_Marker_Test
  imports "RustLight_TV.TV_Operations"
begin

section \<open>A closed-world test for the two generated ZeroNeqOne implementations\<close>

text \<open>The two files are the generated fixtures from 948e329 and 21a2d14.
  Restrict the check to the impl heads and the two unit-variant bodies in
  these single-module crates. No general trait solver is assumed.\<close>

external_file "../../fixtures/tv/original.rs"
external_file "../../fixtures/tv/fixed.rs"

local_setup \<open>fn lthy =>
  let
    val dir = Resources.master_directory (Proof_Context.theory_of lthy)
    fun fixture name =
      let val src = File.read (Path.append dir (Path.explode ("../../fixtures/tv/" ^ name ^ ".rs")))
      in Local_Theory.define ((Binding.name ("marker_" ^ name), NoSyn),
             ((Binding.name ("marker_" ^ name ^ "_def"), []), HOLogic.mk_string src)) #> snd end
  in lthy |> fixture "original" |> fixture "fixed" end\<close>

datatype (plugins del: quickcheck_full_exhaustive quickcheck_narrowing) marker_fact =
    HasImpl "string list" "string list"
  | BlanketMarker
  | UnitBody "string list" "string list" "string list" "string list"
  | CloneEnum "string list"

fun marker_facts :: "symtab \<Rightarrow> item \<Rightarrow> marker_fact list" where
  "marker_facts tab (IImpl _ gs (Some (TyAdt tr [])) (TyAdt p []) [] methods) =
    (let cls = path_names tab (written_path tr); typ = path_names tab (written_path p) in
      case gs of
        [] \<Rightarrow> HasImpl cls typ # (case methods of
          [IFn (FnDecl _ _ (FnSig n [] [] _ []) (Body [] (Some (Expr (EPath q []) _))))] \<Rightarrow>
            [UnitBody cls typ (path_names tab [n]) (path_names tab (written_path q))]
          | _ \<Rightarrow> [])
      | [GPType i [BTrait a [], BTrait b []]] \<Rightarrow>
          (if cls = [''ZeroNeqOne''] \<and> written_path p = [i] \<and> methods = [] \<and>
              path_names tab a = [''One''] \<and> path_names tab b = [''Zero'']
           then [BlanketMarker] else [])
      | _ \<Rightarrow> [])"
| "marker_facts tab (IEnum [Derive [DClone]] _ n [] [] _) = [CloneEnum (path_names tab [n])]"
| "marker_facts _ _ = []"

definition marker_input where
  "marker_input src = (case parse_crate [([],source_bytes src)] of
    Some (Crate tab [Module [] items]) \<Rightarrow> concat (map (marker_facts tab) items)
    | _ \<Rightarrow> [])"

definition generated_candidates where
  "generated_candidates facts = filter (\<lambda>t.
     List.member facts (CloneEnum t) \<and> List.member facts (HasImpl [''Equal''] t) \<and>
     List.member facts (HasImpl [''Zero''] t) \<and> List.member facts (HasImpl [''One''] t) \<and>
     (List.member facts BlanketMarker \<or> List.member facts (HasImpl [''ZeroNeqOne''] t)))
     [[''Nat''],[''Collapsed'']]"

definition same_only where
  "same_only facts = (List.member facts (UnitBody [''Zero''] [''Collapsed''] [''zero''] [''Collapsed'',''Only'']) \<and>
                      List.member facts (UnitBody [''One''] [''Collapsed''] [''one''] [''Collapsed'',''Only'']))"

lemma parsed_candidates:
  "generated_candidates (marker_input marker_original) = [[''Nat''],[''Collapsed'']] \<and>
   generated_candidates (marker_input marker_fixed) = [[''Nat'']] \<and>
   same_only (marker_input marker_original) \<and> same_only (marker_input marker_fixed)"
  unfolding marker_original_def marker_fixed_def by eval

text \<open>In either fixture the two Collapsed methods give the same value.
  Any functional interpretation therefore assigns them the same meaning.
  This is a necessary condition; other method obligations remain separate.\<close>

definition marker_laws where
  "marker_laws facts \<longleftrightarrow> validates_instances (set (generated_candidates facts))
    (\<lambda>t (z,o'). if t = [''Nat''] then z = 0 \<and> o' = 1
               else t = [''Collapsed''] \<and> same_only facts \<and> z = o')
    (\<lambda>(z,o'). (z::nat) \<noteq> o') (\<lambda>_ _. True)"

theorem original_violates_marker: "\<not> marker_laws (marker_input marker_original)"
  using parsed_candidates unfolding marker_laws_def validates_instances_def
  by (auto split: prod.splits)

theorem fixed_passes_marker: "marker_laws (marker_input marker_fixed)"
  using parsed_candidates unfolding marker_laws_def validates_instances_def
  by (auto intro!: exI[of _ "(0::nat,1::nat)"])

end
