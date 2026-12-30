theory Parse_Types
  imports Lexer
begin

fun ty_map_options :: "('a \<Rightarrow> 'b option) \<Rightarrow> 'a list \<Rightarrow> 'b list option" where
  "ty_map_options f [] = Some []"
| "ty_map_options f (x # xs) = (case f x of None \<Rightarrow> None | Some y \<Rightarrow>
    map_option ((#) y) (ty_map_options f xs))"

fun ty_sum :: "nat list \<Rightarrow> nat" where
  "ty_sum [] = 0"
| "ty_sum (n # ns) = n + ty_sum ns"

fun ty_node_count :: "lexeme \<Rightarrow> nat" where
  "ty_node_count (Atom k s) = 1"
| "ty_node_count (Group d ts) = Suc (ty_sum (map ty_node_count ts))"

definition ty_fuel :: "lexeme list \<Rightarrow> nat" where
  "ty_fuel ts = 2 * Suc (ty_sum (map ty_node_count ts))"

definition ty_ident :: "string \<Rightarrow> bool" where
  "ty_ident s = (s \<noteq> [] \<and> s \<notin> set
    [''_'', ''r#_'', ''r#self'', ''r#Self'', ''r#super'', ''r#crate'', ''as'', ''async'', ''await'', ''break'', ''const'', ''continue'', ''dyn'', ''else'',
     ''enum'', ''extern'', ''false'', ''fn'', ''for'', ''if'', ''impl'', ''in'', ''let'', ''loop'',
     ''match'', ''mod'', ''move'', ''mut'', ''pub'', ''ref'', ''return'', ''static'', ''struct'',
     ''trait'', ''true'', ''type'', ''unsafe'', ''use'', ''where'', ''while'',
     ''abstract'', ''become'', ''box'', ''do'', ''final'', ''gen'', ''macro'', ''override'', ''priv'',
     ''try'', ''typeof'', ''unsized'', ''virtual'', ''yield''] \<and> hd s \<noteq> CHR 0x27)"

definition decl_name :: "string \<Rightarrow> bool" where
  "decl_name n = (ty_ident n \<and> n \<notin> set [''self'', ''Self'', ''crate'', ''super''])"

text \<open>Only a pattern binding may use the method receiver keyword.
  Keep declaration names, field names and type parameters unchanged.\<close>
definition binding_name :: "string \<Rightarrow> bool" where
  "binding_name s = (decl_name s \<or> s = ''self'')"

fun ty_lifetime :: "lexeme \<Rightarrow> string option" where
  "ty_lifetime (Atom k s) =
    (if (k = NameTok \<or> k = LiteralTok) \<and> tl s \<noteq> [] \<and> hd s = CHR 0x27 \<and> last s \<noteq> CHR 0x27
        \<and> (decl_name (tl s) \<or> tl s \<in> set [''static'', ''_''])
     then Some s else None)"
| "ty_lifetime _ = None"

definition ty_sym :: "string \<Rightarrow> lexeme" where "ty_sym = Atom PunctTok"

fun ty_same_atom :: "lexeme \<Rightarrow> lexeme \<Rightarrow> bool" where
  "ty_same_atom (Atom k s) (Atom l v) = (k = l \<and> s = v)"
| "ty_same_atom _ _ = False"

fun ty_starts :: "lexeme \<Rightarrow> lexeme list \<Rightarrow> bool" where
  "ty_starts t [] = False"
| "ty_starts t (x # xs) = ty_same_atom t x"

fun ty_angle_delta :: "lexeme \<Rightarrow> nat \<times> nat" where
  "ty_angle_delta (Atom PunctTok s) =
    (if s = ''<'' then (1,0) else if s = ''<<'' then (2,0)
     else if s = ''>'' then (0,1) else if s = ''>>'' then (0,2) else (0,0))"
| "ty_angle_delta _ = (0,0)"

fun ty_split_aux :: "lexeme \<Rightarrow> nat \<Rightarrow> lexeme list \<Rightarrow> lexeme list \<Rightarrow> lexeme list list" where
  "ty_split_aux sep depth acc [] = [rev acc]"
| "ty_split_aux sep depth acc (t # ts) =
    (if depth = 0 \<and> ty_same_atom t sep then rev acc # ty_split_aux sep 0 [] ts
     else let (a,b) = ty_angle_delta t in ty_split_aux sep (depth+a-b) (t # acc) ts)"

definition ty_parts :: "lexeme \<Rightarrow> lexeme list \<Rightarrow> lexeme list list" where
  "ty_parts sep ts = ty_split_aux sep 0 [] ts"

definition ty_csv :: "lexeme list \<Rightarrow> lexeme list list" where
  "ty_csv ts = (let ps = ty_parts (ty_sym '','') ts in
       if last ps = [] then butlast ps else ps)"

text \<open>Groups are already balanced by the lexer. In an angle list, a shift
  token may supply two closing brackets. Leave the second one for the caller
  when it follows the end of this list.\<close>
fun ty_take_angles :: "nat \<Rightarrow> lexeme list \<Rightarrow> lexeme list \<Rightarrow> (lexeme list \<times> lexeme list) option" where
  "ty_take_angles n acc [] = None"
| "ty_take_angles n acc (t # ts) =
    (let (a,b) = ty_angle_delta t in
     if b > n then Some (rev acc @ replicate n (ty_sym ''>''), replicate (b-n-1) (ty_sym ''>'') @ ts)
     else ty_take_angles (n+a-b) (t # acc) ts)"

fun ty_open_angles :: "lexeme list \<Rightarrow> (lexeme list \<times> lexeme list) option" where
  "ty_open_angles (Atom PunctTok s # ts) =
    (if s = ''<'' then ty_take_angles 0 [] ts
     else if s = ''<<'' then ty_take_angles 1 [ty_sym ''<''] ts else None)"
| "ty_open_angles _ = None"

type_synonym 'a reader = "lexeme list \<Rightarrow> ('a \<times> lexeme list) option"

definition whole :: "'a reader \<Rightarrow> lexeme list \<Rightarrow> 'a option" where
  "whole r ts = (case r ts of Some (x, []) \<Rightarrow> Some x | _ \<Rightarrow> None)"

definition symbol :: "symtab \<Rightarrow> string \<Rightarrow> sym_id option" where
  "symbol tab s = lookup_symbol tab (source_bytes s)"

fun take_name :: "symtab \<Rightarrow> sym_id reader" where
  "take_name tab (Atom NameTok s # ts) =
     (if decl_name s then map_option (\<lambda>n. (n, ts)) (symbol tab s) else None)"
| "take_name _ _ = None"

fun path_segments :: "symtab \<Rightarrow> path_id reader" where
  "path_segments tab (Atom NameTok s # Atom PunctTok sep # (Atom NameTok next # ts)) =
     (if sep = ''::'' then do {
        n \<leftarrow> (if ty_ident s then symbol tab s else None);
        (ns, rest) \<leftarrow> path_segments tab (Atom NameTok next # ts);
        Some (n # ns, rest)
      } else map_option (\<lambda>n. ([n], Atom PunctTok sep # Atom NameTok next # ts))
           (if ty_ident s then symbol tab s else None))"
| "path_segments tab (Atom NameTok s # ts) =
     map_option (\<lambda>n. ([n], ts)) (if ty_ident s then symbol tab s else None)"
| "path_segments _ _ = None"

fun read_path :: "symtab \<Rightarrow> path_id reader" where
  "read_path tab (Atom PunctTok s # ts) =
    (if s = ''::'' then do {
      root \<leftarrow> symbol tab [];
      (ns, rest) \<leftarrow> path_segments tab ts;
      Some (root # ns, rest)
    } else None)"
| "read_path tab ts = path_segments tab ts"

definition path_names :: "symtab \<Rightarrow> path_id \<Rightarrow> string list" where
  "path_names tab ns = map (\<lambda>n. source_chars (case_option [] id (spelling tab n))) ns"

definition int_types :: "(string \<times> int_ty) list" where
  "int_types = [(''u8'', U8), (''u16'', U16), (''u32'', U32), (''u64'', U64),
    (''u128'', U128), (''usize'', Usize), (''i8'', I8), (''i16'', I16),
    (''i32'', I32), (''i64'', I64), (''i128'', I128), (''isize'', Isize)]"

definition decode_integer :: "string \<Rightarrow> (int \<times> int_ty option) option" where
  "decode_integer s =
    (let prefix = take 2 s;
         radix = (if prefix = ''0x'' then 16 else if prefix = ''0o'' then 8
                  else if prefix = ''0b'' then 2 else 10);
         text = (if radix = 10 then s else drop 2 s);
         allowed = take radix ''0123456789abcdef'';
         is_digit = (\<lambda>c. (c \<in> set allowed \<or> (radix = 16 \<and> c \<in> set ''ABCDEF'')));
         (digits, suffix) = lx_span (\<lambda>c. is_digit c \<or> c = CHR ''_'') text;
         n = foldl (\<lambda>v c. v * radix + lx_hex_value c) 0 (filter is_digit digits)
     in if \<not> list_ex is_digit digits then None else
        if suffix = [] then Some (int n, None)
        else map_option (\<lambda>t. (int n, Some t)) (map_of int_types suffix))"

definition utf8_chars :: "nat \<Rightarrow> string" where
  "utf8_chars n =
    (if n < 128 then [char_of n]
     else let cont = (\<lambda>shift. char_of (128 + n div (64 ^ shift) mod 64)) in
       if n < 2048 then [char_of (192 + n div 64), cont 0]
       else if n < 65536 then [char_of (224 + n div 4096), cont 1, cont 0]
       else [char_of (240 + n div 262144), cont 2, cont 1, cont 0])"

definition utf8_scalar :: "string \<Rightarrow> nat option" where
  "utf8_scalar text = (case map of_char text of [] \<Rightarrow> None | first # tail \<Rightarrow>
     let (remaining, initial, minimum) =
       (if first < 128 then (0, first, 0)
        else if first \<ge> 192 \<and> first < 224 then (1, first - 192, 128)
        else if first \<ge> 224 \<and> first < 240 then (2, first - 224, 2048)
        else if first \<ge> 240 \<and> first < 248 then (3, first - 240, 65536)
        else (4, 0, 1114112));
         value = foldl (\<lambda>n b. 64 * n + (b - 128)) initial tail
     in if length tail = remaining \<and> list_all (\<lambda>b. 128 \<le> b \<and> b < 192) tail \<and>
        minimum \<le> value \<and> value < 1114112 \<and> (value < 55296 \<or> value > 57343)
     then Some value else None)"

definition continuation_space :: "char \<Rightarrow> bool" where
  "continuation_space c = (c \<in> set [CHR '' '', CHR 0x09, CHR 0x0A, CHR 0x0D])"

primrec escaped_chars :: "nat \<Rightarrow> bool \<Rightarrow> string \<Rightarrow> string option" where
  "escaped_chars 0 bytes text = (if text = [] then Some [] else None)"
| "escaped_chars (Suc fuel) bytes text = (case text of [] \<Rightarrow> Some []
     | c # rest \<Rightarrow> if c \<noteq> CHR 0x5C then map_option ((#) c) (escaped_chars fuel bytes rest)
       else do {
         (part, tail) \<leftarrow> lx_escape bytes (CHR 0x22) rest;
         case part of [x] \<Rightarrow>
           (if x = CHR 0x0A then escaped_chars fuel bytes (dropWhile continuation_space tail)
            else do {
              value \<leftarrow> map_of [(CHR ''n'', CHR 0x0A), (CHR ''r'', CHR 0x0D), (CHR ''t'', CHR 0x09),
                 (CHR ''0'', CHR 0x00), (CHR 0x27, CHR 0x27), (CHR 0x22, CHR 0x22), (CHR 0x5C, CHR 0x5C)] x;
              map_option ((#) value) (escaped_chars fuel bytes tail)
            })
         | [first, second] \<Rightarrow> escaped_chars fuel bytes (dropWhile continuation_space tail)
         | [first, a, b] \<Rightarrow>
             map_option ((#) (char_of (16 * lx_hex_value a + lx_hex_value b))) (escaped_chars fuel bytes tail)
         | _ \<Rightarrow>
             (let value = foldl (\<lambda>n d. 16 * n + lx_hex_value d) 0 (filter lx_hex part)
              in map_option (append (utf8_chars value)) (escaped_chars fuel bytes tail))
       })"

definition string_lit :: "bool \<Rightarrow> string \<Rightarrow> lit" where
  "string_lit bytes text = (if bytes then LByteStr else LStr) (source_bytes text)"

text \<open>Source line endings are normalized before decoding escapes. An
  escaped carriage return is part of the literal value.\<close>
fun literal_line_endings :: "string \<Rightarrow> string" where
  "literal_line_endings (c # d # cs) =
     (if c = CHR 0x0D \<and> d = CHR 0x0A then d # literal_line_endings cs
      else c # literal_line_endings (d # cs))"
| "literal_line_endings cs = cs"

definition read_literal_text :: "string \<Rightarrow> lit option" where
  "read_literal_text text =
    (let bytes = take 1 text = ''b'';
         quoted = (if bytes then tl text else text)
     in case quoted of [] \<Rightarrow> None | q # body \<Rightarrow>
       if q = CHR 0x22 \<or> q = CHR 0x27 then do {
         chars \<leftarrow> escaped_chars (length body) bytes (literal_line_endings (butlast body));
         if q = CHR 0x22 then Some (string_lit bytes chars)
         else if bytes then (case chars of [c] \<Rightarrow> Some (LByte (byte_of_char c)) | _ \<Rightarrow> None)
         else map_option LChar (utf8_scalar chars)
       } else if q = CHR ''r'' then
         (let (hashes, contents) = lx_span ((=) (CHR ''#'')) body in
           if lx_starts ((=) (CHR 0x22)) contents then
             Some (string_lit bytes (literal_line_endings (take (length contents - length hashes - 2) (tl contents))))
           else None)
       else map_option (\<lambda>(v,t). LInt v t) (decode_integer text))"

definition read_lit :: "lexeme \<Rightarrow> lit option" where
  "read_lit tok = (case tok of
       Atom NameTok s \<Rightarrow>
         if s = ''true'' then Some (LBool True) else if s = ''false'' then Some (LBool False) else None
     | Atom LiteralTok s \<Rightarrow> read_literal_text s
     | Group Round [] \<Rightarrow> Some LUnit
     | _ \<Rightarrow> None)"

fun read_lifetime :: "symtab \<Rightarrow> lexeme \<Rightarrow> lt option" where
  "read_lifetime tab t = (case ty_lifetime t of
     None \<Rightarrow> None | Some s \<Rightarrow>
       if tl s = ''static'' then Some LtStatic else if tl s = ''_'' then Some LtAnon
       else map_option LtNamed (symbol tab (tl s)))"

fun take_mut :: "lexeme list \<Rightarrow> mut \<times> lexeme list" where
  "take_mut (Atom NameTok s # ts) =
    (if s = ''mut'' then (Mut, ts) else (Shared, Atom NameTok s # ts))"
| "take_mut ts = (Shared, ts)"

definition named_type :: "string \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> ty" where
  "named_type s path args = (case args of
     [] \<Rightarrow> if s = ''bool'' then TyBool else if s = ''Self'' then TySelf
       else if s = ''BigInt'' then TyBigInt else if s = ''str'' then TyStr
       else (case map_of int_types s of Some t \<Rightarrow> TyInt t | None \<Rightarrow> TyAdt (source_path path) [])
   | [t] \<Rightarrow> if s = ''Box'' then TyContainer path CBox t
       else if s = ''Rc'' then TyContainer path CRc t
       else if s = ''PhantomData'' then TyContainer path CPhantom t
       else TyAdt (source_path path) [t]
   | _ \<Rightarrow> TyAdt (source_path path) args)"

definition qualified_type :: "string list \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> ty" where
  "qualified_type names path args = (case args of [t] \<Rightarrow>
     (let segments = (if take 1 names = [[]] then tl names else names) in
        if segments = [''std'',''boxed'',''Box''] then TyContainer path CBox t
        else if segments = [''std'',''rc'',''Rc''] then TyContainer path CRc t
        else if segments = [''std'',''marker'',''PhantomData''] then TyContainer path CPhantom t
        else TyAdt (source_path path) args)
   | _ \<Rightarrow> TyAdt (source_path path) args)"

definition path_type :: "symtab \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> ty" where
  "path_type tab path args = (let names = path_names tab path in case names of
      [s] \<Rightarrow> named_type s path args | _ \<Rightarrow> qualified_type names path args)"

primrec read_type :: "nat \<Rightarrow> symtab \<Rightarrow> ty reader" where
  "read_type 0 tab ts = None"
| "read_type (Suc fuel) tab ts = (case ts of
     Atom PunctTok s # rest \<Rightarrow>
       (if s = ''&'' then
          (let (l, tail) = (case rest of [] \<Rightarrow> (None, [])
               | t # more \<Rightarrow> (case read_lifetime tab t of None \<Rightarrow> (None, rest)
                    | Some lt \<Rightarrow> (Some lt, more)));
               (m, tail') = take_mut tail
           in map_option (\<lambda>(t, r). (TyRef l m t, r)) (read_type fuel tab tail'))
        else if s = ''&&'' then
          map_option (apfst (TyRef None Shared)) (read_type fuel tab (ty_sym ''&'' # rest))
        else if s = ''!'' then Some (TyNever, rest)
        else if s = ''::'' then do {
          (p, r) \<leftarrow> read_path tab ts;
          case ty_open_angles r of
            None \<Rightarrow> Some (path_type tab p [], r)
          | Some (as, more) \<Rightarrow> map_option (\<lambda>ts. (path_type tab p ts, more))
              (ty_map_options (whole (read_type fuel tab)) (ty_csv as))
        } else None)
   | Group Round args # rest \<Rightarrow>
       map_option (\<lambda>ts. (case ts of [] \<Rightarrow> TyUnit | [t] \<Rightarrow>
         (if ty_parts (ty_sym '','') args = [args] then t else TyTuple [t])
          | _ \<Rightarrow> TyTuple ts, rest)) (ty_map_options (whole (read_type fuel tab)) (ty_csv args))
   | Group Square args # rest \<Rightarrow>
       (case ty_parts (ty_sym '';'') args of [a] \<Rightarrow>
           map_option (\<lambda>t. (TySlice t, rest)) (whole (read_type fuel tab) a)
        | [a, [Atom LiteralTok n]] \<Rightarrow> do {
            t \<leftarrow> whole (read_type fuel tab) a;
            (v, suffix) \<leftarrow> decode_integer n;
            if suffix = None then Some (TyArray t (nat v), rest) else None
          } | _ \<Rightarrow> None)
   | Atom NameTok s # rest \<Rightarrow>
       (if s = ''_'' then Some (TyInfer, rest)
        else if s = ''dyn'' then (case rest of Atom NameTok f # Group Round args # more \<Rightarrow>
           if f = ''Fn'' then do {
             params \<leftarrow> ty_map_options (whole (read_type fuel tab)) (ty_csv args);
             if ty_starts (ty_sym ''->'') more then
               map_option (\<lambda>(t,r). (TyDynFn params t,r)) (read_type fuel tab (tl more))
             else Some (TyDynFn params TyUnit, more)
           } else None | _ \<Rightarrow> None)
        else do {
          (p, r) \<leftarrow> read_path tab ts;
          case ty_open_angles r of
            None \<Rightarrow> Some (path_type tab p [], r)
          | Some (as, more) \<Rightarrow> map_option (\<lambda>ts. (path_type tab p ts, more))
              (ty_map_options (whole (read_type fuel tab)) (ty_csv as))
        })
   | _ \<Rightarrow> None)"

fun split_plain :: "lexeme \<Rightarrow> lexeme list \<Rightarrow> lexeme list \<times> lexeme list" where
  "split_plain sep [] = ([], [])"
| "split_plain sep (t # ts) =
    (if ty_same_atom sep t then ([], t # ts)
     else apfst ((#) t) (split_plain sep ts))"

fun split_delimited :: "lexeme \<Rightarrow> lexeme list \<Rightarrow> lexeme list list" where
  "split_delimited sep [] = []"
| "split_delimited sep (t # ts) =
    (let parts = split_delimited sep ts in
     if ty_same_atom sep t then [] # parts
     else case parts of [] \<Rightarrow> [[t]] | p # ps \<Rightarrow> (t # p) # ps)"

definition generic_args :: "nat \<Rightarrow> symtab \<Rightarrow> ty list reader" where
  "generic_args fuel tab ts = (if ty_starts (ty_sym ''::'') ts then do {
     (args, rest) \<leftarrow> ty_open_angles (tl ts);
     tys \<leftarrow> ty_map_options (whole (read_type fuel tab)) (ty_csv args);
     Some (tys, rest)
   } else Some ([], ts))"

fun read_pattern_integer :: "lexeme list \<Rightarrow> lit option" where
  "read_pattern_integer [Atom LiteralTok word] =
    (case read_literal_text word of Some (LInt v t) \<Rightarrow> Some (LInt v t)
       | Some (LByte b) \<Rightarrow> Some (LByte b) | _ \<Rightarrow> None)"
| "read_pattern_integer [Atom PunctTok sign, Atom LiteralTok word] =
    (if sign = ''-'' then map_option (\<lambda>(v,t). LInt (-v) t) (decode_integer word) else None)"
| "read_pattern_integer _ = None"

definition read_integer_range_pattern :: "lexeme list \<Rightarrow> pat option" where
  "read_integer_range_pattern ts =
    (let endpoint = (\<lambda>xs. if xs = [] then Some None else map_option Some (read_pattern_integer xs));
         range = (\<lambda>lo kind hi. do {
           lower \<leftarrow> endpoint lo;
           upper \<leftarrow> endpoint hi;
           Some (PRange lower kind upper)
         });
         (lo,closed) = split_plain (ty_sym ''..='') ts
     in case closed of
       _ # hi \<Rightarrow> if hi = [] then None else range lo Closed hi
     | [] \<Rightarrow> (case split_plain (ty_sym ''..'') ts of
         (lo,_ # hi) \<Rightarrow> if lo = [] \<and> hi = [] then None else range lo HalfOpen hi
       | _ \<Rightarrow> None))"

primrec read_pattern :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> pat option" where
  "read_pattern 0 tab ts = None"
| "read_pattern (Suc fuel) tab ts =
    (let parse = read_pattern fuel tab; alts = split_delimited (ty_sym ''|'') ts in
     if length alts > 1 then map_option POr (ty_map_options parse alts) else
     case read_integer_range_pattern ts of Some p \<Rightarrow> Some p
     | None \<Rightarrow> (case ts of
       [Atom NameTok s] \<Rightarrow>
         (if s = ''_'' then Some PWild else case read_lit (Atom NameTok s) of
            Some l \<Rightarrow> Some (PLit l)
          | None \<Rightarrow> map_option PRawIdent (if binding_name s then symbol tab s else None))
     | [Atom NameTok m, Atom NameTok s] \<Rightarrow>
         (if m = ''mut'' \<and> binding_name s then map_option (PVar Mut \<circ> Raw) (symbol tab s) else None)
     | [Group Round args] \<Rightarrow> (case args of [] \<Rightarrow> Some (PLit LUnit) | _ \<Rightarrow>
         if ty_parts (ty_sym '','') args = [args] then parse args
         else map_option PTuple (ty_map_options parse (ty_csv args)))
     | Atom PunctTok s # rest \<Rightarrow>
         (if s = ''&'' then (let (m, more) = take_mut rest in map_option (PRef m) (parse more))
          else if s = ''-'' then map_option PLit (read_pattern_integer ts)
          else None)
     | [t] \<Rightarrow> map_option PLit (read_lit t)
     | _ \<Rightarrow>
       (case split_plain (ty_sym ''@'') ts of
         (lhs, _ # rhs) \<Rightarrow> do {
           p \<leftarrow> parse lhs; q \<leftarrow> parse rhs;
           case p of PRawIdent n \<Rightarrow> Some (PAt Shared (Raw n) q)
             | PVar m n \<Rightarrow> Some (PAt m n q) | _ \<Rightarrow> None
         }
       | _ \<Rightarrow> (case read_path tab ts of
           Some (p, []) \<Rightarrow> Some (PCtor (source_path p) None)
         | Some (p, [Group Round args]) \<Rightarrow> map_option (PCtor (source_path p) \<circ> Some) (ty_map_options parse (ty_csv args))
         | Some (p, [Group Curly args]) \<Rightarrow>
             (let fields = ty_csv args; rest = (fields \<noteq> [] \<and> last fields = [ty_sym ''..'']);
                  field = (\<lambda>tokens. do {
                    (n, more) \<leftarrow> take_name tab tokens;
                    if more = [] then Some (n, PRawIdent n)
                    else if ty_starts (ty_sym '':'') more then map_option (Pair n) (parse (tl more))
                    else None
                  })
              in map_option (\<lambda>fs. PStruct (source_path p) fs rest)
                   (ty_map_options field (if rest then butlast fields else fields)))
         | Some (p, suffix) \<Rightarrow> do {
             (ts, tail) \<leftarrow> generic_args fuel tab suffix;
             if ts = [] \<or> \<not> ty_starts (ty_sym ''::'') tail then None
             else map_option (PAssocUnit (source_path p) ts) (whole (take_name tab) (tl tail))
           }
         | None \<Rightarrow> None))))"

definition token_name :: "string \<Rightarrow> lexeme" where "token_name = Atom NameTok"

definition after_token :: "lexeme \<Rightarrow> lexeme list \<Rightarrow> lexeme list option" where
  "after_token t ts = (if ty_starts t ts then Some (tl ts) else None)"

definition read_bound :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> bound option" where
  "read_bound fuel tab ts =
    (case ts of [t] \<Rightarrow> (case read_lifetime tab t of Some l \<Rightarrow> Some (BLifetime l)
      | None \<Rightarrow> map_option (\<lambda>p. BTrait p []) (whole (read_path tab) ts))
     | _ \<Rightarrow> do {
        (p,r) \<leftarrow> read_path tab ts;
        case r of [] \<Rightarrow> Some (BTrait p []) | _ \<Rightarrow> do {
          (args, tail) \<leftarrow> ty_open_angles r;
          if tail = [] then map_option (BTrait p)
            (ty_map_options (whole (read_type fuel tab)) (ty_csv args)) else None
        }
     })"

definition read_bounds :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> bound list option" where
  "read_bounds fuel tab ts = ty_map_options (read_bound fuel tab) (ty_parts (ty_sym ''+'') ts)"

definition read_gparam :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> gparam option" where
  "read_gparam fuel tab ts =
    (case ts of [t] \<Rightarrow> (case read_lifetime tab t of Some l \<Rightarrow> Some (GPLifetime l)
       | None \<Rightarrow> map_option (\<lambda>n. GPType n []) (whole (take_name tab) ts))
     | _ \<Rightarrow> do {
        (n, rest) \<leftarrow> take_name tab ts;
        rhs \<leftarrow> after_token (ty_sym '':'') rest;
        map_option (GPType n) (read_bounds fuel tab rhs)
     })"

definition read_generics :: "nat \<Rightarrow> symtab \<Rightarrow> gparam list reader" where
  "read_generics fuel tab ts = (if ty_starts (ty_sym ''<'') ts then do {
    (args, rest) \<leftarrow> ty_open_angles ts;
    gs \<leftarrow> ty_map_options (read_gparam fuel tab) (ty_csv args);
    Some (gs, rest)
  } else Some ([], ts))"

definition read_where_pred :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> wpred option" where
  "read_where_pred fuel tab ts =
    (case ty_parts (ty_sym '':'') ts of [lhs, rhs] \<Rightarrow>
       (case lhs of [v] \<Rightarrow> (case read_lifetime tab v of Some l \<Rightarrow>
          map_option (WLifetime l)
            (ty_map_options (\<lambda>part. case part of [t] \<Rightarrow> read_lifetime tab t | _ \<Rightarrow> None)
              (ty_parts (ty_sym ''+'') rhs))
        | None \<Rightarrow> do {
            t \<leftarrow> whole (read_type fuel tab) lhs;
            map_option (WType t) (read_bounds fuel tab rhs)
          })
       | _ \<Rightarrow> do {
           t \<leftarrow> whole (read_type fuel tab) lhs;
           map_option (WType t) (read_bounds fuel tab rhs)
         }) | _ \<Rightarrow> None)"

fun header_end :: "lexeme \<Rightarrow> bool" where
  "header_end (Group Curly _) = True"
| "header_end (Atom PunctTok p) = (p = '';'' \<or> p = ''='')"
| "header_end _ = False"

definition read_where :: "nat \<Rightarrow> symtab \<Rightarrow> wpred list reader" where
  "read_where fuel tab ts = (if ty_starts (token_name ''where'') ts then do {
     let (body, rest) = (takeWhile (Not \<circ> header_end) (tl ts), dropWhile (Not \<circ> header_end) (tl ts));
     ws \<leftarrow> ty_map_options (read_where_pred fuel tab) (ty_csv body);
     if ws = [] then None else Some (ws, rest)
   } else Some ([], ts))"

definition read_param :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> (pat \<times> ty) option" where
  "read_param fuel tab ts = (case ty_parts (ty_sym '':'') ts of [p,t] \<Rightarrow> do {
      lhs \<leftarrow> read_pattern fuel tab p;
      rhs \<leftarrow> whole (read_type fuel tab) t;
      Some (lhs,rhs)
    } | _ \<Rightarrow> None)"

definition read_fn_sig :: "nat \<Rightarrow> symtab \<Rightarrow> fn_sig reader" where
  "read_fn_sig fuel tab ts = do {
     (n, rest) \<leftarrow> take_name tab ts;
     (ps, tail) \<leftarrow> read_generics fuel tab rest;
     case tail of Group Round args # more \<Rightarrow> do {
       params \<leftarrow> ty_map_options (read_param fuel tab) (ty_csv args);
       (ret, suffix) \<leftarrow> (if ty_starts (ty_sym ''->'') more then
           map_option (apfst Some) (read_type fuel tab (tl more)) else Some (None, more));
       (ws, end) \<leftarrow> read_where fuel tab suffix;
       Some (FnSig n ps params ret ws, end)
     } | _ \<Rightarrow> None
   }"

end
