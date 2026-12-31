import RustLight.Syntax.Traversal

/-!
# Lexer

`theories/frontend/Lexer.thy`. The source is a list of bytes, written as
characters below 256. The tokens are grouped by their brackets.
-/

namespace RustLight

inductive Delim
  | Round | Square | Curly
  deriving Repr, BEq, DecidableEq, Inhabited

inductive LexKind
  | NameTok | LiteralTok | PunctTok | CommentTok
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Lexeme
  | Atom (k : LexKind) (s : String)
  | Group (d : Delim) (ts : List Lexeme)
  deriving Repr, BEq, Inhabited

open Lexeme Delim LexKind

def source_bytes (s : String) : Bytes := s.toList.map fun c => UInt8.ofNat c.toNat

def source_chars (bs : Bytes) : List Char := bs.map fun b => Char.ofNat b.toNat

/-! ## Words, literals and punctuation -/

def lx_digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def lx_name_start (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

def lx_name_char (c : Char) : Bool := lx_name_start c || lx_digit c

def lx_space (c : Char) : Bool := [' ', '\t', '\n', '\x0b', '\x0c', '\r'].contains c

/-- A byte of a character outside ASCII, and one that is not a continuation. -/
def digit7 (c : Char) : Bool := c.toNat ≥ 128
def digit6 (c : Char) : Bool := c.toNat / 64 % 2 == 1

def lx_starts {α} (p : α → Bool) : List α → Bool
  | [] => false
  | c :: _ => p c

def lx_strip : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | _ :: _, [] => none
  | a :: as, c :: cs => if a == c then lx_strip as cs else none

abbrev Chunk := List Char × List Char

def lx_span (p : Char → Bool) (cs : List Char) : Chunk := (cs.takeWhile p, cs.dropWhile p)

def lx_prepend (pre : List Char) (chunk : Chunk) : Chunk := (pre ++ chunk.1, chunk.2)

def int_suffixes : List String :=
  ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"]

def lx_number_suffix (floating : Bool) (part : Chunk) : Option Chunk :=
  let (suffix, tail) := lx_span lx_name_char part.2
  let word := String.ofList suffix
  if ["", "f32", "f64"].contains word || (!floating && int_suffixes.contains word)
  then some (part.1 ++ suffix, tail) else none

def lx_no_suffix (part : Chunk) : Option Chunk :=
  if lx_starts lx_name_start part.2 then none else some part

def lx_hex (c : Char) : Bool := lx_digit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def lx_hex_value (c : Char) : Nat :=
  if lx_digit c then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + c.toNat - 'a'.toNat
  else if 'A' ≤ c && c ≤ 'F' then 10 + c.toNat - 'A'.toNat
  else 16

def hex_number (ds : List Char) : Nat := ds.foldl (fun v c => v * 16 + lx_hex_value c) 0

def lx_scalar_escape (ds : List Char) : Bool :=
  let n := hex_number (ds.filter lx_hex)
  n < 1114112 && (n < 55296 || n > 57343)

/-- The escape after a backslash, in a literal closed by `quote`. -/
def lx_escape (bytes : Bool) (quote : Char) : List Char → Option Chunk
  | [] => none
  | c :: rest =>
    if ['\'', '"', '\\', 'n', 'r', 't', '0'].contains c || (quote == '"' && c == '\n')
    then some ([c], rest)
    else if quote == '"' && c == '\r' && lx_starts (· == '\n') rest
    then some ([c, '\n'], rest.drop 1)
    else if c == 'x' then
      let ds := rest.take 2
      if ds.length == 2 && ds.all lx_hex && (bytes || lx_starts ("01234567".toList.contains ·) ds)
      then some (c :: ds, rest.drop 2) else none
    else if !bytes && c == 'u' && lx_starts (· == '{') rest then
      let (ds, tail) := lx_span (fun d => lx_hex d || d == '_') (rest.drop 1)
      if lx_starts lx_hex ds && (ds.filter lx_hex).length ≤ 6 && lx_scalar_escape ds
          && lx_starts (· == '}') tail
      then some ("u{".toList ++ ds ++ ['}'], tail.drop 1) else none
    else none

def lx_quoted (bytes : Bool) (q : Char) : List Char → Option Chunk
  | [] => none
  | c :: cs =>
    if c == q then some ([c], cs)
    else if c == '\\' then match cs with
      | [] => none
      | d :: ds =>
        if (lx_escape bytes q (d :: ds)).isNone then none
        else (lx_quoted bytes q ds).map (lx_prepend [c, d])
    else if bytes && digit7 c then none
    else (lx_quoted bytes q cs).map (lx_prepend [c])

def lx_raw_body (hashes : List Char) : List Char → Option Chunk
  | [] => none
  | c :: cs =>
    if c == '"' then match lx_strip hashes cs with
      | some rest => some (c :: hashes, rest)
      | none => (lx_raw_body hashes cs).map (lx_prepend [c])
    else (lx_raw_body hashes cs).map (lx_prepend [c])

/-- What is left after a block comment; comments nest. -/
def lx_block_comment (depth : Nat) : List Char → Option (List Char)
  | [] | [_] => none
  | c :: d :: cs =>
    if c == '*' && d == '/' then if depth == 0 then some cs else lx_block_comment (depth - 1) cs
    else if c == '/' && d == '*' then lx_block_comment (depth + 1) cs
    else lx_block_comment depth (d :: cs)

def lx_char_body (bytes : Bool) : List Char → Bool
  | [] => false
  | c :: cs =>
    if c == '\\' then match lx_escape bytes '\'' cs with
      | some (_, []) => true
      | _ => false
    else if digit7 c then !bytes && cs.length ≤ 3 && cs.all fun d => digit7 d && !digit6 d
    else cs.isEmpty && !['\n', '\r', '\t', '\''].contains c

def lx_char_literal (bytes : Bool) (cs : List Char) : Option Chunk := do
  let (body, rest) ← lx_quoted bytes '\'' cs
  if lx_char_body bytes body.dropLast then lx_no_suffix ('\'' :: body, rest) else none

/-- After an apostrophe: a character literal or a lifetime. -/
def lx_apo (cs : List Char) : Option (LexKind × Chunk) :=
  if lx_starts lx_name_start cs then
    let (w, rest) := lx_span lx_name_char cs
    if lx_starts (· == '\'') rest then
      if lx_char_body false w
      then (lx_no_suffix ('\'' :: w ++ ['\''], rest.drop 1)).map (LiteralTok, ·) else none
    else if w == ['r'] && lx_starts (· == '#') rest && lx_starts lx_name_start (rest.drop 1)
    then some (NameTok, lx_prepend "'r#".toList (lx_span lx_name_char (rest.drop 1)))
    else some (NameTok, ('\'' :: w, rest))
  else (lx_char_literal false cs).map (LiteralTok, ·)

/-- A word, or a literal that begins with a letter. -/
def lx_word (cs : List Char) : Option (LexKind × Chunk) :=
  let (w, rest) := lx_span lx_name_char cs
  let word := String.ofList w
  if ["r", "br", "cr"].contains word then
    let (hs, tail) := lx_span (· == '#') rest
    if lx_starts (· == '"') tail then
      if hs.length > 255 then none
      else (lx_raw_body hs (tail.drop 1)).bind fun chunk =>
        if word == "br" && chunk.1.any digit7 then none
        else (lx_no_suffix (lx_prepend (w ++ hs ++ ['"']) chunk)).map (LiteralTok, ·)
    else if word == "r" && hs == ['#'] && lx_starts lx_name_start tail
    then some (NameTok, lx_prepend "r#".toList (lx_span lx_name_char tail))
    else some (NameTok, (w, rest))
  else if ["b", "c"].contains word && lx_starts (· == '"') rest then
    (lx_quoted (word == "b") '"' (rest.drop 1)).bind fun chunk =>
      (lx_no_suffix (lx_prepend (w ++ ['"']) chunk)).map (LiteralTok, ·)
  else if word == "b" && lx_starts (· == '\'') rest then
    (lx_char_literal true (rest.drop 1)).map fun chunk => (LiteralTok, lx_prepend w chunk)
  else some (NameTok, (w, rest))

def lx_num_char (c : Char) : Bool := lx_digit c || c == '_'

def lx_decimal (cs : List Char) : Option Chunk := lx_number_suffix false (lx_span lx_num_char cs)

def lx_numeric (cs : List Char) : Option Chunk :=
  let tag := String.ofList (cs.take 2)
  if ["0b", "0o", "0x"].contains tag then
    let allowed := if tag == "0b" then "01" else if tag == "0o" then "01234567"
      else "0123456789abcdefABCDEF"
    let (ds, rest) := lx_span (fun d => d == '_' || allowed.toList.contains d) (cs.drop 2)
    if ds.any (allowed.toList.contains ·) && !lx_starts lx_digit rest
    then lx_number_suffix false (cs.take 2 ++ ds, rest) else none
  else lx_decimal cs

def lx_punctuation (cs : List Char) : Option Chunk :=
  if [">>=", "<<=", "..=", "..."].contains (String.ofList (cs.take 3)) then some (cs.take 3, cs.drop 3)
  else if ["::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "+=", "-=", "*=", "/=",
      "%=", "&=", "|=", "^=", ".."].contains (String.ofList (cs.take 2))
  then some (cs.take 2, cs.drop 2)
  else if lx_starts ("()[]{};,:.@#!$?=<>+-*/%&|^~".toList.contains ·) cs
  then some (cs.take 1, cs.drop 1) else none

/-- The next token; a comment is returned with an empty spelling. -/
def lx_next : List Char → Option (LexKind × Chunk)
  | [] => none
  | c :: cs =>
    if lx_name_start c then lx_word (c :: cs)
    else if lx_digit c then (lx_numeric (c :: cs)).map (LiteralTok, ·)
    else if c == '"' then (lx_quoted false c cs).bind fun chunk =>
      (lx_no_suffix (lx_prepend [c] chunk)).map (LiteralTok, ·)
    else if c == '\'' then lx_apo cs
    else if c == '/' && lx_starts (· == '/') cs then
      some (CommentTok, ([], cs.dropWhile (· != '\n')))
    else if c == '/' && lx_starts (· == '*') cs then
      (lx_block_comment 0 (cs.drop 1)).map fun rest => (CommentTok, ([], rest))
    else (lx_punctuation (c :: cs)).map (PunctTok, ·)

/-! ## Grouping by brackets -/

def lx_delim (s : String) : Option Delim :=
  if s == "(" then some Round else if s == "[" then some Square
  else if s == "{" then some Curly else none

def lx_close : Delim → String
  | Round => ")"
  | Square => "]"
  | Curly => "}"

def lx_scan : Nat → List Char → List Lexeme → List (Delim × List Lexeme) → Option (List Lexeme)
  | _, [], acc, stk => if stk.isEmpty then some acc.reverse else none
  | 0, _ :: _, _, _ => none
  | fuel + 1, c :: rest, acc, stk =>
    if lx_space c then lx_scan fuel (rest.dropWhile lx_space) acc stk
    else match lx_next (c :: rest) with
      | none => none
      | some (CommentTok, _, tail) => lx_scan fuel tail acc stk
      | some (PunctTok, chars, tail) =>
        let s := String.ofList chars
        match lx_delim s with
        | some d => lx_scan fuel tail [] ((d, acc) :: stk)
        | none =>
          if [")", "]", "}"].contains s then match stk with
            | [] => none
            | (d, outer) :: frames =>
              if s == lx_close d then lx_scan fuel tail (Group d acc.reverse :: outer) frames else none
          else lx_scan fuel tail (Atom PunctTok s :: acc) stk
      | some (k, chars, tail) => lx_scan fuel tail (Atom k (String.ofList chars) :: acc) stk

/-- The tokens of a source text, without its byte order mark. -/
def lex_text (cs : List Char) : Option (List Lexeme) :=
  let src := (lx_strip ['\u00ef', '\u00bb', '\u00bf'] cs).getD cs
  lx_scan src.length src [] []

mutual

/-- The names among the tokens, in order. -/
def token_names : Lexeme → List String
  | Atom NameTok s => [if s.startsWith "'" then String.ofList (s.toList.drop 1) else s]
  | Atom _ _ => []
  | Group _ ts => tokens_names ts

def tokens_names : List Lexeme → List String
  | [] => []
  | t :: ts => token_names t ++ tokens_names ts

end

/-- The names in the expansion of a macro, which need not be in the source
(Lean only). -/
def expansion_names (macro_name : String) : List String :=
  if macro_name == "vec" then ["std", "vec", "Vec", "new", "from", "from_elem"]
  else if ["assert_eq", "assert_ne", "debug_assert_eq", "debug_assert_ne"].contains macro_name
  then ["left_val", "right_val"] else []

/-- The table of symbols with all the names of a source text. -/
def intern_tokens (tab : Symtab) (ts : List Lexeme) : Symtab :=
  let names := tokens_names ts
  ("" :: names ++ names.flatMap expansion_names).foldl (fun t s => (intern t (source_bytes s)).1) tab

end RustLight
