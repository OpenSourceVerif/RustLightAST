theory Parser
  imports Parse_Items
begin

fun inner_lint_group :: "lexeme \<Rightarrow> bool" where
  "inner_lint_group (Group Square [name, Group Round args]) = ty_same_atom name (Atom NameTok ''allow'')"
| "inner_lint_group _ = False"

fun strip_inner_lints :: "lexeme list \<Rightarrow> lexeme list" where
  "strip_inner_lints ts = (case ts of [] \<Rightarrow> [] | t # rest \<Rightarrow>
     if ty_same_atom t (ty_sym ''#'') \<and> ty_starts (ty_sym ''!'') rest
       \<and> lx_starts inner_lint_group (drop 1 rest)
     then strip_inner_lints (drop 2 rest) else ts)"

definition parse_text :: "symtab \<Rightarrow> string \<Rightarrow> (symtab \<times> module) option" where
  "parse_text tab source = do {
     tokens \<leftarrow> lex_text source;
     let body = strip_inner_lints tokens;
     let tab' = intern_tokens tab body;
     let fuel = Suc (ty_fuel body);
     items \<leftarrow> read_many fuel (read_item fuel tab') body;
     Some (tab', Module [] items)
   }"

definition parse_module :: "symtab \<Rightarrow> byte list \<Rightarrow> (symtab \<times> module) option" where
  "parse_module tab source = parse_text tab (source_chars source)"

fun parse_modules :: "symtab \<Rightarrow> (byte list list \<times> byte list) list \<Rightarrow> (symtab \<times> module list) option" where
  "parse_modules tab [] = Some (tab, [])"
| "parse_modules tab ((name, source) # sources) =
   (let (path, tab') = fold (\<lambda>segment (path, current).
      let (next, s) = intern current segment in (path @ [s], next)) name ([], tab)
    in do {
      (names, parsed_module) \<leftarrow> parse_module tab' source;
      (final, modules) \<leftarrow> parse_modules names sources;
      Some (final, (case parsed_module of Module _ items \<Rightarrow> Module path items) # modules)
    })"

definition parse_crate :: "(byte list list \<times> byte list) list \<Rightarrow> crate option" where
  "parse_crate sources = map_option (\<lambda>(tab, modules). Crate tab modules)
    (parse_modules initial_symtab sources)"

end
