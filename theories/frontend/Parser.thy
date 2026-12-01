theory Parser
  imports Parse_Items
begin

fun strip_inner_lints :: "lexeme list \<Rightarrow> lexeme list" where
  "strip_inner_lints (Atom PunctTok hash # Atom PunctTok bang #
      Group Square [Atom NameTok lint, Group Round args] # ts) =
    (if hash = ''#'' \<and> bang = ''!'' \<and> lint = ''allow'' then strip_inner_lints ts
     else Atom PunctTok hash # Atom PunctTok bang # Group Square [Atom NameTok lint, Group Round args] # ts)"
| "strip_inner_lints ts = ts"

definition parse_module :: "symtab \<Rightarrow> byte list \<Rightarrow> (symtab \<times> module) option" where
  "parse_module tab source = do {
     tokens \<leftarrow> lex_source source;
     let body = strip_inner_lints tokens;
     let tab' = intern_tokens tab body;
     let fuel = Suc (ty_fuel body);
     items \<leftarrow> read_many fuel (read_item fuel tab') body;
     Some (tab', Module [] items)
   }"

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
