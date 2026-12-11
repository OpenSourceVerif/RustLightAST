theory Parser
  imports Parse_Items
begin

definition parse_text :: "symtab \<Rightarrow> string \<Rightarrow> (symtab \<times> module) option" where
  "parse_text tab source = do {
     tokens \<leftarrow> lex_text source;
     tab' \<leftarrow> intern_tokens tab tokens;
     let fuel = Suc (ty_fuel tokens);
     items \<leftarrow> read_module_items fuel (read_item fuel tab') tokens;
     Some (tab', Module [] items)
   }"

definition parse_module :: "symtab \<Rightarrow> byte list \<Rightarrow> (symtab \<times> module) option" where
  "parse_module tab source = parse_text tab (source_chars source)"

fun intern_path :: "symtab \<Rightarrow> byte list list \<Rightarrow> (symtab \<times> path_id) option" where
  "intern_path tab [] = Some (tab, [])"
| "intern_path tab (s # ss) = do {
     (next, i) \<leftarrow> intern tab s;
     (final, path) \<leftarrow> intern_path next ss;
     Some (final, i # path)
   }"

fun parse_modules :: "symtab \<Rightarrow> (byte list list \<times> byte list) list \<Rightarrow> (symtab \<times> module list) option" where
  "parse_modules tab [] = Some (tab, [])"
| "parse_modules tab ((name, source) # sources) = do {
      (tab', path) \<leftarrow> intern_path tab name;
      (names, parsed_module) \<leftarrow> parse_module tab' source;
      (final, modules) \<leftarrow> parse_modules names sources;
      Some (final, (case parsed_module of Module _ items \<Rightarrow> Module path items) # modules)
    }"

definition parse_crate :: "(byte list list \<times> byte list) list \<Rightarrow> crate option" where
  "parse_crate sources = map_option (\<lambda>(tab, modules). Crate tab modules)
    (parse_modules initial_symtab sources)"

end
