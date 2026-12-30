theory TV_Links
  imports RustLight_TV_Library.TV_Library
begin

section \<open>Closed elaboration facts only\<close>

type_synonym tv_declaration = "path_id \<times> ty_context \<times> (pat \<times> ty) list \<times> blk"
type_synonym tv_item = "string list \<times> path_id \<times> tv_declaration"

definition tv_names where
  "tv_names g ns \<longleftrightarrow> ns \<noteq> [] \<and>
     list_all (\<lambda>n. lookup_symbol (symbols g) (source_bytes n) \<noteq> None) ns"

definition tv_link :: "genv \<Rightarrow> tv_item \<Rightarrow> bool" where
  "tv_link g row = (case row of (ns,p,decl) \<Rightarrow>
    tv_names g ns \<and> p4_path g ns = p \<and> function_context g p \<noteq> None \<and>
    prepare_call g p [] = Some (g,decl))"

definition tv_links where
  "tv_links g rows \<longleftrightarrow> check_definitions g \<and> list_all (tv_link g) rows"

lemma tv_linkD:
  "tv_link g (ns,p,d) \<Longrightarrow> p4_path g ns = p"
  "tv_link g (ns,p,d) \<Longrightarrow> function_context g p \<noteq> None"
  "tv_link g (ns,p,d) \<Longrightarrow> prepare_call g p [] = Some (g,d)"
  by (simp_all add: tv_link_def)

text \<open>The first two cases check the declaration, with no selection of
  witnesses for symbolic type arguments. Only monomorphic requests ask for a body.\<close>
definition tv_inspect ::
  "genv \<Rightarrow> integer \<times> integer list list \<Rightarrow> integer \<times> Code_Evaluation.term option" where
  "tv_inspect g row = (let ns = map (source_chars \<circ> import_octets) (snd row) in
    if \<not> tv_names g ns then (0,None)
    else let p = p4_path g ns in
    if fst row = 2 then (if trait_signature g (butlast p) (last p) = None then (0,None)
      else (2,None))
    else if function_context g p = None then (0,None)
    else if fst row = 1 then (1,None)
    else case prepare_call g p [] of None \<Rightarrow> (0,None)
    | Some (scope,d) \<Rightarrow> (3,Some (Code_Evaluation.term_of (p,d))))"

definition tv_inspect_file where
  "tv_inspect_file files names = do {
    c \<leftarrow> parse_crate (map (map_prod (map import_octets) import_octets) (library_files files));
    let g = build_genv c;
    if check_definitions g then Some (map (tv_inspect g) names) else None }"

end
