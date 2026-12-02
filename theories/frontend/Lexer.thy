theory Lexer
  imports RL_Syntax_Util "HOL-Library.Monad_Syntax"
begin

datatype delim = Round | Square | Curly
datatype lex_kind = NameTok | LiteralTok | PunctTok | CommentTok
datatype lexeme = Atom lex_kind string | Group delim "lexeme list"

definition source_bytes :: "string \<Rightarrow> byte list" where
  "source_bytes = map byte_of_char"

definition source_chars :: "byte list \<Rightarrow> string" where
  "source_chars = map char_of_byte"

subsection \<open>Words, literals and punctuation\<close>

definition lx_digit :: "char \<Rightarrow> bool" where
  "lx_digit c = (c \<in> set ''0123456789'')"

definition lx_name_start :: "char \<Rightarrow> bool" where
  "lx_name_start c = (c \<in> set ''abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_'')"

definition lx_name_char :: "char \<Rightarrow> bool" where
  "lx_name_char c = (lx_name_start c \<or> lx_digit c)"

definition lx_space :: "char \<Rightarrow> bool" where
  "lx_space c = (c \<in> set [CHR '' '', CHR 0x09, CHR 0x0A, CHR 0x0B, CHR 0x0C, CHR 0x0D])"

fun lx_starts :: "('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> bool" where
  "lx_starts p [] = False"
| "lx_starts p (c # cs) = p c"

fun lx_strip :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list option" where
  "lx_strip [] cs = Some cs"
| "lx_strip (a # as) [] = None"
| "lx_strip (a # as) (c # cs) = (if a = c then lx_strip as cs else None)"

type_synonym lx_chunk = "string \<times> string"

definition lx_span :: "(char \<Rightarrow> bool) \<Rightarrow> string \<Rightarrow> lx_chunk" where
  "lx_span p cs = (takeWhile p cs, dropWhile p cs)"

definition lx_prepend :: "string \<Rightarrow> lx_chunk \<Rightarrow> lx_chunk" where
  "lx_prepend prefix chunk = (prefix @ fst chunk, snd chunk)"

definition lx_number_suffix :: "bool \<Rightarrow> lx_chunk \<Rightarrow> lx_chunk option" where
  "lx_number_suffix floating part = (let (word,rest) = part; (suffix,tail) = lx_span lx_name_char rest in
     if suffix \<in> set [[], ''f32'', ''f64''] \<or> (\<not> floating \<and> suffix \<in> set
       [''u8'',''u16'',''u32'',''u64'',''u128'',''usize'',''i8'',''i16'',''i32'',''i64'',''i128'',''isize''])
     then Some (word @ suffix,tail) else None)"

definition lx_no_suffix :: "lx_chunk \<Rightarrow> lx_chunk option" where
  "lx_no_suffix part = (if lx_starts lx_name_start (snd part) then None else Some part)"

definition lx_hex :: "char \<Rightarrow> bool" where
  "lx_hex c = (lx_digit c \<or> c \<in> set ''abcdefABCDEF'')"

definition lx_hex_value :: "char \<Rightarrow> nat" where
  "lx_hex_value c = (if c \<in> set ''ABCDEF'' then 10 + length (takeWhile ((\<noteq>) c) ''ABCDEF'')
    else length (takeWhile ((\<noteq>) c) ''0123456789abcdef''))"

definition lx_scalar_escape :: "string \<Rightarrow> bool" where
  "lx_scalar_escape ds = (let n = foldl (\<lambda>v c. v * 16 + lx_hex_value c) 0 (filter lx_hex ds)
    in n < 1114112 \<and> (n < 55296 \<or> n > 57343))"

definition lx_escape :: "bool \<Rightarrow> char \<Rightarrow> string \<Rightarrow> lx_chunk option" where
  "lx_escape bytes quote cs = (case cs of [] \<Rightarrow> None | c # rest \<Rightarrow>
     if c \<in> set [CHR 0x27, CHR 0x22, CHR 0x5C, CHR ''n'', CHR ''r'', CHR ''t'', CHR ''0'']
        \<or> (quote = CHR 0x22 \<and> c = CHR 0x0A) then Some ([c], rest)
     else if quote = CHR 0x22 \<and> c = CHR 0x0D \<and> lx_starts ((=) (CHR 0x0A)) rest
        then Some ([c, CHR 0x0A], tl rest)
     else if c = CHR ''x'' then
       (let ds = take 2 rest in if length ds = 2 \<and> list_all lx_hex ds \<and> (bytes \<or> hd ds \<in> set ''01234567'')
         then Some (c # ds, drop 2 rest) else None)
     else if \<not> bytes \<and> c = CHR ''u'' \<and> lx_starts ((=) (CHR ''{'')) rest then
       (let (ds, tail) = lx_span (\<lambda>d. lx_hex d \<or> d = CHR ''_'') (tl rest) in
          if lx_starts lx_hex ds \<and> length (filter lx_hex ds) \<le> 6 \<and> lx_scalar_escape ds \<and> lx_starts ((=) (CHR ''}'')) tail
          then Some (''u{'' @ ds @ ''}'', tl tail) else None)
     else None)"

fun lx_quoted :: "bool \<Rightarrow> char \<Rightarrow> string \<Rightarrow> lx_chunk option" where
  "lx_quoted bytes q [] = None"
| "lx_quoted bytes q (c # cs) = (if c = q then Some ([c], cs)
    else if c = CHR 0x5C then (case cs of [] \<Rightarrow> None | d # ds \<Rightarrow>
      if Option.is_none (lx_escape bytes q cs) then None
      else map_option (lx_prepend [c,d]) (lx_quoted bytes q ds))
    else if bytes \<and> digit7 c then None else map_option (lx_prepend [c]) (lx_quoted bytes q cs))"

fun lx_raw_body :: "string \<Rightarrow> string \<Rightarrow> lx_chunk option" where
  "lx_raw_body hashes [] = None"
| "lx_raw_body hashes (c # cs) =
    (if c = CHR 0x22 then (case lx_strip hashes cs of
       Some rest \<Rightarrow> Some (c # hashes, rest)
     | None \<Rightarrow> map_option (lx_prepend [c]) (lx_raw_body hashes cs))
     else map_option (lx_prepend [c]) (lx_raw_body hashes cs))"

fun lx_block_comment :: "nat \<Rightarrow> string \<Rightarrow> lx_chunk option" where
  "lx_block_comment depth [] = None"
| "lx_block_comment depth [c] = None"
| "lx_block_comment depth (c # d # cs) =
    (if c = CHR ''*'' \<and> d = CHR ''/'' then
       (if depth = 0 then Some ([c,d], cs)
        else map_option (lx_prepend [c,d]) (lx_block_comment (depth - 1) cs))
     else if c = CHR ''/'' \<and> d = CHR ''*'' then
       map_option (lx_prepend [c,d]) (lx_block_comment (Suc depth) cs)
     else map_option (lx_prepend [c]) (lx_block_comment depth (d # cs)))"

definition lx_char_body :: "bool \<Rightarrow> string \<Rightarrow> bool" where
  "lx_char_body bytes s = (case s of [] \<Rightarrow> False | c # cs \<Rightarrow>
     if c = CHR 0x5C then (case lx_escape bytes (CHR 0x27) cs of Some (_, []) \<Rightarrow> True | _ \<Rightarrow> False) else
     if digit7 c then \<not> bytes \<and> length cs \<le> 3 \<and> list_all (\<lambda>d. digit7 d \<and> \<not> digit6 d) cs
     else cs = [] \<and> c \<notin> set [CHR 0x0A, CHR 0x0D, CHR 0x09, CHR 0x27])"

definition lx_char_literal :: "bool \<Rightarrow> string \<Rightarrow> lx_chunk option" where
  "lx_char_literal bytes cs = (case lx_quoted bytes (CHR 0x27) cs of
     Some (body, rest) \<Rightarrow> (if lx_char_body bytes (butlast body)
       then lx_no_suffix (CHR 0x27 # body, rest) else None)
    | None \<Rightarrow> None)"

definition lx_apo :: "string \<Rightarrow> (lex_kind \<times> lx_chunk) option" where
  "lx_apo cs =
     (if lx_starts lx_name_start cs then
       (let (w,rest) = lx_span lx_name_char cs in
         if lx_starts ((=) (CHR 0x27)) rest then
           (if lx_char_body False w then map_option (Pair LiteralTok) (lx_no_suffix (CHR 0x27 # w @ [CHR 0x27], tl rest)) else None)
         else if w = ''r'' \<and> lx_starts ((=) (CHR ''#'')) rest \<and> lx_starts lx_name_start (tl rest)
           then Some (NameTok, lx_prepend (CHR 0x27 # ''r#'') (lx_span lx_name_char (tl rest)))
         else Some (NameTok, (CHR 0x27 # w, rest)))
      else map_option (Pair LiteralTok) (lx_char_literal False cs))"

definition lx_word :: "string \<Rightarrow> (lex_kind \<times> lx_chunk) option" where
  "lx_word cs = (let (w, rest) = lx_span lx_name_char cs in
    if w \<in> set [''r'', ''br'', ''cr''] then
      (let (hs, tail) = lx_span ((=) (CHR ''#'')) rest in
       if lx_starts ((=) (CHR 0x22)) tail then
         (if length hs > 255 then None else Option.bind (lx_raw_body hs (tl tail)) (\<lambda>chunk.
           if w = ''br'' \<and> list_ex digit7 (fst chunk) then None else
             map_option (Pair LiteralTok) (lx_no_suffix (lx_prepend (w @ hs @ [CHR 0x22]) chunk))))
       else if w = ''r'' \<and> hs = ''#'' \<and> lx_starts lx_name_start tail
         then Some (NameTok, lx_prepend ''r#'' (lx_span lx_name_char tail))
       else Some (NameTok, (w, rest)))
    else if w \<in> set [''b'', ''c''] \<and> lx_starts ((=) (CHR 0x22)) rest then
       Option.bind (lx_quoted (w = ''b'') (CHR 0x22) (tl rest)) (\<lambda>chunk.
         map_option (Pair LiteralTok) (lx_no_suffix (lx_prepend (w @ [CHR 0x22]) chunk)))
    else if w = ''b'' \<and> lx_starts ((=) (CHR 0x27)) rest then
       map_option (\<lambda>chunk. (LiteralTok, lx_prepend w chunk)) (lx_char_literal True (tl rest))
    else Some (NameTok, (w, rest)))"

definition lx_num_char :: "char \<Rightarrow> bool" where
  "lx_num_char c = (lx_digit c \<or> c = CHR ''_'')"

definition lx_decimal :: "string \<Rightarrow> lx_chunk option" where
  "lx_decimal cs = lx_number_suffix False (lx_span lx_num_char cs)"

definition lx_numeric :: "string \<Rightarrow> lx_chunk option" where
  "lx_numeric cs = (let tag = take 2 cs in
    if tag \<in> set [''0b'', ''0o'', ''0x''] then
       (let allowed = (if tag = ''0b'' then ''01'' else if tag = ''0o'' then ''01234567''
              else ''0123456789abcdefABCDEF'');
            (ds, rest) = lx_span (\<lambda>d. d = CHR ''_'' \<or> d \<in> set allowed) (drop 2 cs)
        in if list_ex (\<lambda>d. d \<in> set allowed) ds \<and> \<not> lx_starts lx_digit rest
           then lx_number_suffix False (tag @ ds, rest) else None)
    else lx_decimal cs)"

definition lx_punctuation :: "string \<Rightarrow> lx_chunk option" where
  "lx_punctuation cs = (let triple = take 3 cs; pair = take 2 cs in
    if triple \<in> set [''>>='', ''<<='', ''..='', ''...''] then Some (triple, drop 3 cs)
    else if pair \<in> set [''::'', ''->'', ''=>'', ''=='', ''!='', ''<='', ''>='', ''&&'', ''||'',
        ''<<'', ''>>'', ''+='', ''-='', ''*='', ''/='', ''%='', ''&='', ''|='', ''^='', ''..'']
      then Some (pair, drop 2 cs)
    else if lx_starts (\<lambda>c. c \<in> set ''()[]{};,:.@#!$?=<>+-*/%&|^~'') cs
      then Some (take 1 cs, drop 1 cs) else None)"

definition lx_next :: "string \<Rightarrow> (lex_kind \<times> lx_chunk) option" where
  "lx_next input = (case input of [] \<Rightarrow> None | c # cs \<Rightarrow>
    if lx_name_start c then lx_word input
     else if lx_digit c then map_option (Pair LiteralTok) (lx_numeric input)
     else if c = CHR 0x22 then Option.bind (lx_quoted False c cs) (\<lambda>chunk.
       map_option (Pair LiteralTok) (lx_no_suffix (lx_prepend [c] chunk)))
     else if c = CHR 0x27 then lx_apo cs
     else if c = CHR ''/'' \<and> lx_starts ((=) c) cs then
       Some (CommentTok, lx_prepend ''//'' (lx_span (\<lambda>d. d \<noteq> CHR 0x0A) (tl cs)))
     else if c = CHR ''/'' \<and> lx_starts ((=) (CHR ''*'')) cs then
       map_option (\<lambda>chunk. (CommentTok, lx_prepend ''/*'' chunk)) (lx_block_comment 0 (tl cs))
     else map_option (Pair PunctTok) (lx_punctuation input))"

subsection \<open>Delimiter grouping\<close>

definition lx_delim :: "string \<Rightarrow> delim option" where
  "lx_delim s = (if s = ''('' then Some Round else if s = ''['' then Some Square
     else if s = ''{'' then Some Curly else None)"

fun lx_close :: "delim \<Rightarrow> string" where
  "lx_close Round = '')''"
| "lx_close Square = '']''"
| "lx_close Curly = ''}''"

text \<open>The Rust export can retain the matching range of the lexer input
  for this spelling. Both representations contain exactly the same bytes.\<close>
definition spelling_view :: "string \<Rightarrow> string \<Rightarrow> string" where
  "spelling_view source chars = chars"

fun lx_scan :: "nat \<Rightarrow> string \<Rightarrow> lexeme list \<Rightarrow>
    (delim \<times> lexeme list) list \<Rightarrow> lexeme list option" where
  "lx_scan fuel cs acc stk =
    (case cs of [] \<Rightarrow> (if stk = [] then Some (rev acc) else None)
     | c # rest \<Rightarrow> if fuel = 0 then None
       else if lx_space c then lx_scan (fuel - 1) (dropWhile lx_space rest) acc stk
       else case lx_next cs of
         None \<Rightarrow> None
       | Some (CommentTok, _, tail) \<Rightarrow> lx_scan (fuel - 1) tail acc stk
       | Some (PunctTok, s, tail) \<Rightarrow>
           (case lx_delim s of Some d \<Rightarrow> lx_scan (fuel - 1) tail [] ((d, acc) # stk)
            | None \<Rightarrow> if s \<in> set ['')'', '']'', ''}''] then
                (case stk of [] \<Rightarrow> None | (d, outer) # frames \<Rightarrow>
                   if s = lx_close d then lx_scan (fuel - 1) tail (Group d (rev acc) # outer) frames
                   else None)
              else lx_scan (fuel - 1) tail (Atom PunctTok (spelling_view cs s) # acc) stk)
       | Some (k, s, tail) \<Rightarrow> lx_scan (fuel - 1) tail (Atom k (spelling_view cs s) # acc) stk)"

definition lex_text :: "string \<Rightarrow> lexeme list option" where
  "lex_text cs =
    (let src = (case lx_strip [CHR 0xEF, CHR 0xBB, CHR 0xBF] cs of None \<Rightarrow> cs | Some rest \<Rightarrow> rest)
     in lx_scan (length src) src [] [])"

definition lex_source :: "byte list \<Rightarrow> lexeme list option" where
  "lex_source bytes = lex_text (source_chars bytes)"

fun token_names :: "lexeme \<Rightarrow> string list" where
  "token_names (Atom NameTok s) = [if hd s = CHR 0x27 then tl s else s]"
| "token_names (Atom _ _) = []"
| "token_names (Group _ ts) = concat (map token_names ts)"

definition intern_tokens :: "symtab \<Rightarrow> lexeme list \<Rightarrow> symtab option" where
  "intern_tokens tab ts =
    fold (\<lambda>s state. Option.bind state (\<lambda>t. map_option fst (intern t (source_bytes s))))
      ([] # concat (map token_names ts)) (Some tab)"

end
