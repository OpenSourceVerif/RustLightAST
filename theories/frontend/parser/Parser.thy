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

text \<open>Tuple variant patterns have no slot for explicit type arguments in
  PCtor. Drop a witness only when the scrutinee is already typed. In
  particular, a generic call can infer its result from the pattern itself.
  A successful rustc check of the input alone does not justify erasure.\<close>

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

text \<open>Formatting borrows the argument and panics with an owned String.
  Passing the argument itself to panic_any can change its type or require
  a borrowed value to live forever.\<close>

definition formatted_payload :: "string \<Rightarrow> lexeme list" where
  "formatted_payload arg =
    [ty_sym ''::'', token_name ''std'', ty_sym ''::'', token_name ''string'', ty_sym ''::'',
     token_name ''ToString'', ty_sym ''::'', token_name ''to_string'', Group Round [ty_sym ''&'',token_name arg]]"

definition generated_step :: "lexeme list \<Rightarrow> (lexeme list \<times> lexeme list) option" where
  "generated_step ts = (case ts of Atom NameTok n # rest \<Rightarrow>
      (if n = ''while'' \<and> ty_starts (token_name ''let'') rest then do {
         let (head,tail) = split_plain (ty_sym ''='') (tl rest);
         case tail of eq # Atom NameTok x # Group Curly body # more \<Rightarrow>
           Some ([token_name ''loop'', Group Curly ([token_name ''if'',token_name ''let''] @ head @
             [eq,token_name x,Group Curly body, token_name ''else'', Group Curly [token_name ''break'',ty_sym '';'']])],more)
         | _ \<Rightarrow> None }
       else if n = ''panic'' then
         (case rest of bang # Group Round [Atom LiteralTok fmt,comma,Atom NameTok arg] # more \<Rightarrow>
            (if bang = ty_sym ''!'' \<and> comma = ty_sym '','' \<and> fmt = [CHR 0x22,CHR ''{'',CHR ''}'',CHR 0x22]
               \<and> decl_name arg then
              Some ([ty_sym ''::'',token_name ''std'',ty_sym ''::'',token_name ''panic'',ty_sym ''::'',
                     token_name ''panic_any'',Group Round (formatted_payload arg)],more) else None)
          | _ \<Rightarrow> None)
       else None)
    | _ \<Rightarrow> None)"

text \<open>The Stage 1 abort protocol constructs a private String buffer
  immediately before its loop and consumes it at the end of the block.
  Keep the direct String payload only for that complete protocol.\<close>

definition abort_tail :: "lexeme list \<Rightarrow> lexeme list option" where
  "abort_tail ts = (let arg = token_name ''abort_message'';
     init = [token_name ''let'',token_name ''mut'',arg,ty_sym ''='',token_name ''std'',ty_sym ''::'',
       token_name ''string'',ty_sym ''::'',token_name ''String'',ty_sym ''::'',token_name ''new'',
       Group Round [],ty_sym '';''];
     tail = drop (length init) ts;
     fmt = Atom LiteralTok [CHR 0x22,CHR ''{'',CHR ''}'',CHR 0x22]
   in if take (length init) ts = init \<and> ty_starts (token_name ''while'') tail then do {
        (body,rest) \<leftarrow> generated_step tail;
        if rest = [token_name ''panic'',ty_sym ''!'',Group Round [fmt,ty_sym '','',arg]]
        then Some (init @ body @ [ty_sym ''::'',token_name ''std'',ty_sym ''::'',token_name ''panic'',
             ty_sym ''::'',token_name ''panic_any'',Group Round [arg]]) else None }
      else None)"

fun generated_sequence :: "nat \<Rightarrow> lexeme list \<Rightarrow> lexeme list" where
  "generated_sequence fuel ts = (case fuel of 0 \<Rightarrow> ts | Suc k \<Rightarrow>
    (let sub = generated_sequence k;
         body = (if ty_starts (token_name ''let'') ts then abort_tail ts else None)
     in case body of Some result \<Rightarrow> result | None \<Rightarrow> case generated_step ts of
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

definition typed_name :: "symtab \<Rightarrow> pat list \<Rightarrow> lexeme list \<Rightarrow> bool" where
  "typed_name tab ps ts = (case ts of [Atom NameTok x] \<Rightarrow>
      (case symbol tab x of None \<Rightarrow> False | Some i \<Rightarrow>
        list_ex (\<lambda>p. case p of PRawIdent j \<Rightarrow> i = j
          | PVar Mut (Raw j) \<Rightarrow> i = j | _ \<Rightarrow> False) ps)
    | _ \<Rightarrow> False)"

definition typed_input :: "symtab \<Rightarrow> pat list \<Rightarrow> lexeme list \<Rightarrow> bool" where
  "typed_input tab ps ts = (case ts of [Group Round xs] \<Rightarrow> list_all (typed_name tab ps) (ty_csv xs)
    | _ \<Rightarrow> typed_name tab ps ts)"

text \<open>Only use the parameters before the first possible shadowing
  statement. For a computed call with an explicit outer witness, move its
  type constraint to an identity on the returned value. This is restricted
  to a call, never a place, and leaves the other arms untouched.
  A non-generic function already fixes its return type independently of
  every arm, so its result is like a typed parameter.\<close>

type_synonym result_heads = "(sym_id \<times> (sym_id \<times> bool)) list"

definition record_head :: "sym_id \<Rightarrow> bool \<Rightarrow> ty option \<Rightarrow> result_heads \<Rightarrow> result_heads" where
  "record_head f fixed ret heads = (case ret of Some (TyAdt (PathRef [n] _) _) \<Rightarrow> (f,n,fixed) # heads | _ \<Rightarrow> heads)"

definition witnessed_call :: "symtab \<Rightarrow> result_heads \<Rightarrow> string \<Rightarrow> lexeme list \<Rightarrow> lexeme list \<Rightarrow> lexeme list option" where
  "witnessed_call tab heads f call arms = (case arms of Atom NameTok owner # rest \<Rightarrow> do {
     callee \<leftarrow> symbol tab f;
     result \<leftarrow> symbol tab owner;
     (actual,fixed) \<leftarrow> map_of heads callee;
     _ \<leftarrow> (if actual = result then Some () else None);
     suffix \<leftarrow> pattern_witness tab owner rest;
     if fixed then Some (token_name ''match'' # call @ [Group Curly (generated_arms (length arms) tab arms)])
     else do {
     (args,tail) \<leftarrow> ty_open_angles (tl rest);
     let ty = [token_name owner,ty_sym ''<''] @ args @ [ty_sym ''>''];
     let value = [ty_sym ''::'',token_name ''std'',ty_sym ''::'',token_name ''convert'',ty_sym ''::'',
          token_name ''identity'',ty_sym ''::'',ty_sym ''<''] @ ty @ [ty_sym ''>'',Group Round call];
     Some (token_name ''match'' # value @ [Group Curly (token_name owner # suffix)]) } }
    | _ \<Rightarrow> None)"

definition generated_body :: "symtab \<Rightarrow> result_heads \<Rightarrow> pat list \<Rightarrow> lexeme list \<Rightarrow> lexeme list" where
  "generated_body tab heads ps ts = (case ts of Atom NameTok n # rest \<Rightarrow>
     (if n = ''match'' then
        (case rest of [x,Group Curly arms] \<Rightarrow>
           (if typed_input tab ps [x] then [token_name n,x,Group Curly (generated_arms (length arms) tab arms)] else ts)
         | [Atom NameTok f,Group Round args,Group Curly arms] \<Rightarrow>
             (if typed_name tab ps [token_name f] \<or>
                 list_ex (\<lambda>p. case p of PRawIdent _ \<Rightarrow> False | PVar Mut (Raw _) \<Rightarrow> False | _ \<Rightarrow> True) ps
              then ts else
               case_option ts id (witnessed_call tab heads f [token_name f,Group Round args] arms))
         | _ \<Rightarrow> ts)
      else if n = ''let'' then (case split_plain (ty_sym ''='') rest of
         (p,eq # more) \<Rightarrow> (let rhs = fst (split_plain (ty_sym '';'') more) in
            if typed_input tab ps rhs \<or> p = rhs then
              token_name n # generated_pattern_tokens (ty_fuel p) tab p @ eq # more
            else ts)
       | _ \<Rightarrow> ts)
      else ts)
    | _ \<Rightarrow> ts)"

text \<open>Normalize shorthand method receivers to Rust's explicit
  receiver syntax. Only the first argument of an fn header is eligible.\<close>
definition explicit_receiver :: "lexeme list \<Rightarrow> lexeme list" where
  "explicit_receiver ts = (let x = token_name ''self''; value = [x,ty_sym '':'',token_name ''Self''];
    ref = [x,ty_sym '':'',ty_sym ''&'',token_name ''Self''];
    tail = (\<lambda>ys. ys = [] \<or> ty_starts (ty_sym '','') ys) in
     if ty_starts x ts \<and> tail (tl ts) then value @ tl ts
     else if ty_starts (ty_sym ''&'') ts \<and> ty_starts x (tl ts) \<and> tail (drop 2 ts)
          then ref @ drop 2 ts else ts)"

definition explicit_parameters :: "lexeme list \<Rightarrow> lexeme list" where
  "explicit_parameters ts = (case ts of Atom NameTok name # Group Round args # more \<Rightarrow>
     Atom NameTok name # Group Round (explicit_receiver args) # more | _ \<Rightarrow> ts)"

fun receiver_headers :: "nat \<Rightarrow> lexeme list \<Rightarrow> lexeme list" where
  "receiver_headers 0 ts = ts"
| "receiver_headers (Suc k) ts = (case ts of
      Atom NameTok n # more \<Rightarrow> Atom NameTok n # receiver_headers k
        (if n = ''fn'' then explicit_parameters more else more)
    | t # more \<Rightarrow> t # receiver_headers k more | [] \<Rightarrow> [])"

text \<open>Only change headers in the immediate body of an impl. In
  particular, do not descend into the token trees of macro rules.\<close>
fun impl_headers :: "bool \<Rightarrow> lexeme list \<Rightarrow> lexeme list" where
  "impl_headers _ [] = []"
| "impl_headers pending (Group Curly body # ts) =
    Group Curly (if pending then receiver_headers (length body) body else body) # impl_headers False ts"
| "impl_headers pending (x # ts) =
    x # impl_headers (x = token_name ''impl'' \<or> (pending \<and> x \<noteq> ty_sym '';'')) ts"

fun generated_functions :: "result_heads \<Rightarrow> nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> lexeme list" where
  "generated_functions heads fuel tab ts = (case fuel of 0 \<Rightarrow> ts | Suc k \<Rightarrow>
    (case ts of [] \<Rightarrow> [] | t # rest \<Rightarrow>
      (let sub = (\<lambda>hs. generated_functions hs k tab);
           decl = (if t = token_name ''fn'' then read_fn_sig (ty_fuel rest) tab rest else None)
       in t # (case decl of
            Some (FnSig f gs params ret _,Group Curly body # more) \<Rightarrow>
              take (length rest - Suc (length more)) rest @
                Group Curly (generated_body tab heads (map fst params) body) # sub (record_head f (case gs of [] \<Rightarrow> True | _ \<Rightarrow> False) ret heads) more
          | _ \<Rightarrow> sub heads rest))))"

text \<open>Token trees passed to a macro are data. Even a semantics-preserving
  desugaring of an ordinary Rust receiver can change the macro's matches.
  Skip the delimiter and all its children, including in nested modules.\<close>
fun generated_groups :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> lexeme list" where
  "generated_groups 0 tab ts = ts"
| "generated_groups (Suc k) tab ts = (case ts of [] \<Rightarrow> [] | t # more \<Rightarrow>
    (let sub = generated_groups k tab in
      case t of Atom NameTok s \<Rightarrow>
       (if ty_starts (ty_sym ''!'') more then
          (let n = (if s = ''macro_rules'' then 3 else 2) in
           t # take n more @ sub (drop n more))
        else t # sub more)
      | Group d body \<Rightarrow>
        (let xs = sub body in
         Group d (if d = Curly then generated_sequence (length xs)
             (generated_functions [] (length xs) tab (impl_headers False xs)) else xs) # sub more)
      | _ \<Rightarrow> t # sub more))"

primrec token_source :: "lexeme \<Rightarrow> string" where
  "token_source (Atom kind s) = s @ '' ''"
| "token_source (Group d ts) = (case d of Round \<Rightarrow> ''('' | Curly \<Rightarrow> ''{'' | Square \<Rightarrow> ''['') @
      concat (map token_source ts) @ lx_close d @ '' ''"

definition generated_tokens :: "symtab \<Rightarrow> lexeme list \<Rightarrow> lexeme list option" where
  "generated_tokens tab ts = (if list_ex (\<lambda>s. s = ''while'' \<or> s = ''let'' \<or> s = ''match'' \<or> s = ''panic'' \<or> s = ''self'')
      (concat (map token_names ts)) then do {
     names \<leftarrow> intern_tokens tab ts;
     let xs = generated_functions [] (length ts) names (impl_headers False (generated_groups (ty_fuel ts) names ts));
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
