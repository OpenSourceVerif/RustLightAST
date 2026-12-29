theory Check
  imports "RustLight_TV_Direct.TV_Resolve" "RustLight_TV_Direct.TV_Certificate"
begin

ML \<open>
val _ =
  let val result = Resources.master_directory @{theory} + Path.basic "static.tsv"
  in if File.exists result then File.rm result else () end
\<close>

rust_import pkg = "pkg"
definition ge where "ge = build_genv pkg"

text \<open>Check the declarations without instantiating type parameters. A path is
  present exactly when both names resolve and the declaration has a function
  context. This does not establish call preparation, visibility or refinement.\<close>
definition has_function :: "string \<times> string \<Rightarrow> bool" where
  "has_function names =
    (case (lookup_symbol (symbols ge) (source_bytes (fst names)),
           lookup_symbol (symbols ge) (source_bytes (snd names))) of
       (Some m, Some f) \<Rightarrow> function_context ge [m,f] \<noteq> None
     | _ \<Rightarrow> False)"

ML \<open>
val _ =
  let
    val ctxt = @{context}
    val dir = Resources.master_directory @{theory}
    val result = dir + Path.basic "static.tsv"
    fun read line =
      (case space_explode "\t" line of
        [m,f] => if m <> "" andalso f <> "" then
            HOLogic.mk_prod (HOLogic.mk_string m, HOLogic.mk_string f)
          else error "Empty module or function name in entries.tsv"
      | _ => error "Expected two columns in entries.tsv")
    val lines = File.read_lines (dir + Path.basic "entries.tsv")
    val names = HOLogic.mk_list @{typ "string \<times> string"} (map read lines)
    val query = @{term "map has_function"} $ names
    val values = Code_Evaluation.dynamic_value_strict ctxt query
    val goal = HOLogic.mk_Trueprop (HOLogic.mk_conj
      (@{term "check_definitions ge"}, HOLogic.mk_eq (query, values)))
    val proof = Goal.prove ctxt [] [] goal (fn {context,...} =>
      CONVERSION (Code_Runtime.dynamic_holds_conv context) 1 THEN
      resolve_tac context [@{thm TrueI}] 1)
    val _ = TV_Certificate.require
      (TV_Certificate.closed proof andalso TV_Certificate.same goal proof andalso
       forall (fn ((name,_),_) => name = "Code_Generator.holds_by_evaluation")
         (Thm_Deps.all_oracles [proof])) "Invalid static proof"
    fun show b =
      if b aconv @{term True} then "true"
      else if b aconv @{term False} then "false"
      else error "Expected a Boolean path result"
    fun row line b = line ^ "\t" ^ show b ^ "\n"
    val rows = map2 row lines (HOLogic.dest_list values)
    val _ = writeln ("STATIC checked declarations and " ^ string_of_int (length rows) ^ " paths")
  in File.write result (implode rows) end
\<close>

end
