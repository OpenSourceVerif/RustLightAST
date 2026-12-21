theory Parser
  imports Parse_Items
begin

definition parse_tokens :: "symtab \<Rightarrow> lexeme list \<Rightarrow> (symtab \<times> module) option" where
  "parse_tokens tab tokens = do {
     tab' \<leftarrow> intern_tokens tab tokens;
     let fuel = Suc (ty_fuel tokens);
     items \<leftarrow> read_module_items fuel (read_item fuel tab') tokens;
     Some (tab', Module [] items)
   }"

section \<open>Generated Rust surface forms\<close>

text \<open>Elaborate syntactic sugar into the existing constructors. Only a
  pattern position can omit variant witnesses: the scrutinee determines the
  ADT instantiation there. Expression paths retain their turbofish, including
  inferred slots. Validate the argument grammar before normalizing a pattern.
  The caller supplies a rustc-checked source module.\<close>

fun pattern_witness :: "symtab \<Rightarrow> string \<Rightarrow> lexeme list \<Rightarrow> lexeme list option" where
  "pattern_witness tab name ts = do {
     (us,tail) \<leftarrow> generic_args (ty_fuel ts) tab ts;
     if us = [] then None else
       (case tail of Atom PunctTok sep # Atom NameTok n # Group Round args # more \<Rightarrow>
         (if sep = ''::'' \<and> decl_name n then Some tail else None)
       | _ \<Rightarrow> if name = ''PhantomData'' \<and> length us = 1 \<and>
                 (tail = [] \<or> ty_starts (ty_sym '','') tail) then Some tail else None) }"

fun generated_pattern_tokens :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> lexeme list" where
  "generated_pattern_tokens fuel tab ts = (case fuel of 0 \<Rightarrow> ts | Suc k \<Rightarrow>
     (let sub = generated_pattern_tokens k tab in case ts of
        [] \<Rightarrow> []
      | Atom NameTok n # more \<Rightarrow> Atom NameTok n # sub (case_option more id (pattern_witness tab n more))
      | Group Round xs # more \<Rightarrow> Group Round (sub xs) # sub more
      | t # more \<Rightarrow> t # sub more))"

text \<open>In the generated abort protocol the formatted argument is the
  constructed String. panic_any takes that payload directly. A while-let
  reevaluates its scrutinee on every iteration and exits on a failed match.\<close>

definition generated_step :: "symtab \<Rightarrow> lexeme list \<Rightarrow> (lexeme list \<times> lexeme list) option" where
  "generated_step tab ts = (let pat = generated_pattern_tokens (ty_fuel ts) tab in
    case ts of Atom NameTok n # rest \<Rightarrow>
      (if n = ''while'' \<and> ty_starts (token_name ''let'') rest then do {
         let (head,tail) = split_plain (ty_sym ''='') (tl rest);
         case tail of eq # Atom NameTok x # Group Curly body # more \<Rightarrow>
           Some ([token_name ''loop'', Group Curly ([token_name ''if'',token_name ''let''] @ pat head @
             [eq,token_name x,Group Curly body, token_name ''else'', Group Curly [token_name ''break'',ty_sym '';'']])],more)
         | _ \<Rightarrow> None }
       else if n = ''panic'' then
         (case rest of bang # Group Round [Atom LiteralTok fmt,comma,Atom NameTok arg] # more \<Rightarrow>
            (if bang = ty_sym ''!'' \<and> comma = ty_sym '','' \<and> fmt = [CHR 0x22,CHR ''{'',CHR ''}'',CHR 0x22]
               \<and> decl_name arg then
              Some ([ty_sym ''::'',token_name ''std'',ty_sym ''::'',token_name ''panic'',ty_sym ''::'',
                     token_name ''panic_any'',Group Round [token_name arg]],more) else None)
          | _ \<Rightarrow> None)
       else if n = ''let'' then (case split_plain (ty_sym ''='') rest of
         (head,eq # more) \<Rightarrow> Some (token_name n # pat head @ [eq],more) | _ \<Rightarrow> None)
       else None)
    | _ \<Rightarrow> None)"

fun generated_sequence :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> lexeme list" where
  "generated_sequence fuel tab ts = (case fuel of 0 \<Rightarrow> ts | Suc k \<Rightarrow>
    (let sub = generated_sequence k tab in case generated_step tab ts of
       Some (prefix,more) \<Rightarrow> prefix @ sub more
     | None \<Rightarrow> (case ts of [] \<Rightarrow> [] | t # rest \<Rightarrow> t # sub rest)))"

text \<open>Groups are already balanced. Work from the inside out. At the
  start of each arm, consume only the pattern before the arrow. Commas in
  type arguments belong to the angle list, not to the arm separator.\<close>

fun generated_arms :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> lexeme list" where
  "generated_arms fuel tab ts = (case fuel of 0 \<Rightarrow> ts | Suc k \<Rightarrow>
     (case split_plain (ty_sym ''=>'') ts of (lhs,arrow # rest) \<Rightarrow>
       (let (p,guard) = split_plain (token_name ''if'') lhs;
            head = generated_pattern_tokens (ty_fuel p) tab p @ guard @ [arrow];
            n = expression_fuel rest
        in case read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) rest of
          Some (e,tail) \<Rightarrow>
            (let more = (if ty_starts (ty_sym '','') tail then tl tail else tail)
             in head @ take (length rest - length more) rest @ generated_arms k tab more)
        | None \<Rightarrow> ts)
      | _ \<Rightarrow> ts))"

primrec generated_group :: "symtab \<Rightarrow> lexeme \<Rightarrow> lexeme" where
  "generated_group tab (Atom kind s) = Atom kind s"
| "generated_group tab (Group d ts) = (let xs = map (generated_group tab) ts in
     Group d (if d = Curly then generated_sequence (length xs) tab (generated_arms (length xs) tab xs) else xs))"

primrec token_source :: "lexeme \<Rightarrow> string" where
  "token_source (Atom kind s) = s @ '' ''"
| "token_source (Group d ts) = (case d of Round \<Rightarrow> ''('' | Curly \<Rightarrow> ''{'' | Square \<Rightarrow> ''['') @
      concat (map token_source ts) @ lx_close d @ '' ''"

definition generated_tokens :: "symtab \<Rightarrow> lexeme list \<Rightarrow> lexeme list option" where
  "generated_tokens tab ts = (if list_ex (\<lambda>s. s = ''while'' \<or> s = ''let'' \<or> s = ''match'')
      (concat (map token_names ts)) then do {
     names \<leftarrow> intern_tokens tab ts;
     let xs = map (generated_group names) ts;
     if xs = ts then None else lex_text (concat (map token_source xs)) } else None)"

definition parse_text :: "symtab \<Rightarrow> string \<Rightarrow> (symtab \<times> module) option" where
  "parse_text tab source = do {
     tokens \<leftarrow> lex_text source;
     case parse_tokens tab tokens of Some x \<Rightarrow> Some x
       | None \<Rightarrow> Option.bind (generated_tokens tab tokens) (parse_tokens tab) }"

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
