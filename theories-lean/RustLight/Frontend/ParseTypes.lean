import RustLight.Frontend.Lexer

/-!
# Types, patterns, generics and signatures

`theories/frontend/parser/Parse_Types.thy`. A reader takes tokens from the front of a
list. The recursion is bounded by a fuel computed from the number of tokens.

Lean only: raw pointers, lifetimes as arguments of a type, constants as the
length of an array, slice patterns, bounds on lifetimes in `<..>`, receivers,
`const` and `unsafe` functions.
-/

namespace RustLight
open Lexeme Delim LexKind

mutual

def ty_node_count : Lexeme → Nat
  | Atom _ _ => 1
  | Group _ ts => ty_nodes_count ts + 1

def ty_nodes_count : List Lexeme → Nat
  | [] => 0
  | t :: ts => ty_node_count t + ty_nodes_count ts

end

def ty_fuel (ts : List Lexeme) : Nat := 2 * (ty_nodes_count ts + 1)

def reserved_words : List String :=
  ["_", "r#_", "r#self", "r#Self", "r#super", "r#crate", "as", "async", "await", "break", "const",
   "continue", "dyn", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop",
   "match", "mod", "move", "mut", "pub", "ref", "return", "static", "struct", "trait", "true", "type",
   "unsafe", "use", "where", "while", "abstract", "become", "box", "do", "final", "gen", "macro",
   "override", "priv", "try", "typeof", "unsized", "virtual", "yield"]

def ty_ident (s : String) : Bool :=
  !s.isEmpty && !reserved_words.contains s && !s.startsWith "'"

def decl_name (n : String) : Bool := ty_ident n && !["self", "Self", "crate", "super"].contains n

/-- The name of a lifetime, without the apostrophe. -/
def ty_lifetime : Lexeme → Option String
  | Atom k s =>
    let name := String.ofList (s.toList.drop 1)
    if (k == NameTok || k == LiteralTok) && !name.isEmpty && s.startsWith "'" && !s.endsWith "'"
        && (decl_name name || ["static", "_"].contains name)
    then some name else none
  | _ => none

def ty_sym (s : String) : Lexeme := Atom PunctTok s

def ty_same_atom : Lexeme → Lexeme → Bool
  | Atom k s, Atom l v => k == l && s == v
  | _, _ => false

def ty_starts (t : Lexeme) : List Lexeme → Bool
  | [] => false
  | x :: _ => ty_same_atom t x

/-- The angle brackets a token opens and closes. -/
def ty_angle_delta : Lexeme → Nat × Nat
  | Atom PunctTok "<" => (1, 0)
  | Atom PunctTok "<<" => (2, 0)
  | Atom PunctTok ">" => (0, 1)
  | Atom PunctTok ">>" => (0, 2)
  | _ => (0, 0)

def ty_split_aux (sep : Lexeme) : Nat → List Lexeme → List Lexeme → List (List Lexeme)
  | _, acc, [] => [acc.reverse]
  | depth, acc, t :: ts =>
    if depth == 0 && ty_same_atom t sep then acc.reverse :: ty_split_aux sep 0 [] ts
    else
      let (a, b) := ty_angle_delta t
      ty_split_aux sep (depth + a - b) (t :: acc) ts

/-- The parts between the separators outside angle brackets. -/
def ty_parts (sep : Lexeme) (ts : List Lexeme) : List (List Lexeme) := ty_split_aux sep 0 [] ts

/-- The parts between commas; the last comma may be a trailing one. -/
def ty_csv (ts : List Lexeme) : List (List Lexeme) :=
  let ps := ty_parts (ty_sym ",") ts
  if ps.getLast? == some [] then ps.dropLast else ps

/-- The tokens up to the end of an angle list. A `>>` may close two lists; the
second `>` is then left for the caller. -/
def ty_take_angles : Nat → List Lexeme → List Lexeme → Option (List Lexeme × List Lexeme)
  | _, _, [] => none
  | n, acc, t :: ts =>
    let (a, b) := ty_angle_delta t
    if b > n then
      some (acc.reverse ++ List.replicate n (ty_sym ">"), List.replicate (b - n - 1) (ty_sym ">") ++ ts)
    else ty_take_angles (n + a - b) (t :: acc) ts

def ty_open_angles : List Lexeme → Option (List Lexeme × List Lexeme)
  | Atom PunctTok "<" :: ts => ty_take_angles 0 [] ts
  | Atom PunctTok "<<" :: ts => ty_take_angles 1 [ty_sym "<"] ts
  | _ => none

abbrev Reader (α : Type) := List Lexeme → Option (α × List Lexeme)

def whole {α} (r : Reader α) (ts : List Lexeme) : Option α :=
  match r ts with
  | some (x, []) => some x
  | _ => none

def symbol (tab : Symtab) (s : String) : Option SymId := lookup_symbol tab (source_bytes s)

def take_name (tab : Symtab) : Reader SymId
  | Atom NameTok s :: ts => if decl_name s then (symbol tab s).map (·, ts) else none
  | _ => none

def path_symbol (tab : Symtab) (s : String) : Option SymId :=
  if ty_ident s then symbol tab s else none

def path_segments (tab : Symtab) : Reader PathId
  | Atom NameTok s :: Atom PunctTok "::" :: Atom NameTok next :: ts => do
    let n ← path_symbol tab s
    let (ns, rest) ← path_segments tab (Atom NameTok next :: ts)
    some (n :: ns, rest)
  | Atom NameTok s :: ts => (path_symbol tab s).map fun n => ([n], ts)
  | _ => none

/-- A path; one that begins with `::` has the empty name as its first. -/
def read_path (tab : Symtab) : Reader PathId
  | Atom PunctTok s :: ts => if s == "::" then do
      let root ← symbol tab ""
      let (ns, rest) ← path_segments tab ts
      some (root :: ns, rest)
    else none
  | ts => path_segments tab ts

def path_names (tab : Symtab) (ns : PathId) : List String :=
  ns.map fun n => String.ofList (source_chars ((spelling tab n).getD []))

/-! ## Literals -/

def int_types : List (String × IntTy) :=
  [("u8", .U8), ("u16", .U16), ("u32", .U32), ("u64", .U64), ("u128", .U128), ("usize", .Usize),
   ("i8", .I8), ("i16", .I16), ("i32", .I32), ("i64", .I64), ("i128", .I128), ("isize", .Isize)]

def decode_integer (word : String) : Option (Int × Option IntTy) :=
  let s := word.toList
  let pre := String.ofList (s.take 2)
  let radix := if pre == "0x" then 16 else if pre == "0o" then 8 else if pre == "0b" then 2 else 10
  let text := if radix == 10 then s else s.drop 2
  let is_digit := fun c => lx_hex_value c < radix
  let (digits, suffix) := lx_span (fun c => is_digit c || c == '_') text
  let n : Nat := (digits.filter is_digit).foldl (fun v c => v * radix + lx_hex_value c) 0
  if !digits.any is_digit then none
  else if suffix.isEmpty then some (n, none)
  else (int_types.lookup (String.ofList suffix)).map fun t => (n, some t)

/-- The UTF-8 bytes of a character. -/
def utf8_chars (n : Nat) : List Char :=
  let cont := fun shift => Char.ofNat (128 + n / 64 ^ shift % 64)
  if n < 128 then [Char.ofNat n]
  else if n < 2048 then [Char.ofNat (192 + n / 64), cont 0]
  else if n < 65536 then [Char.ofNat (224 + n / 4096), cont 1, cont 0]
  else [Char.ofNat (240 + n / 262144), cont 2, cont 1, cont 0]

/-- The character with the given UTF-8 bytes. -/
def utf8_scalar (text : List Char) : Option Nat :=
  match text.map Char.toNat with
  | [] => none
  | first :: tail =>
    let (remaining, initial, minimum) :=
      if first < 128 then (0, first, 0)
      else if first ≥ 192 && first < 224 then (1, first - 192, 128)
      else if first ≥ 224 && first < 240 then (2, first - 224, 2048)
      else if first ≥ 240 && first < 248 then (3, first - 240, 65536)
      else (4, 0, 1114112)
    let value := tail.foldl (fun n b => 64 * n + (b - 128)) initial
    if tail.length == remaining && tail.all (fun b => 128 ≤ b && b < 192) && minimum ≤ value
        && value < 1114112 && (value < 55296 || value > 57343)
    then some value else none

def continuation_space (c : Char) : Bool := [' ', '\t', '\n', '\r'].contains c

def simple_escapes : List (Char × Char) :=
  [('n', '\n'), ('r', '\r'), ('t', '\t'), ('0', '\x00'), ('\'', '\''), ('"', '"'), ('\\', '\\')]

/-- The value of the text of a literal with escapes. -/
def escaped_chars (bytes : Bool) : Nat → List Char → Option (List Char)
  | 0, text => if text.isEmpty then some [] else none
  | _ + 1, [] => some []
  | fuel + 1, c :: rest =>
    if c != '\\' then (escaped_chars bytes fuel rest).map (c :: ·)
    else do
      let (part, tail) ← lx_escape bytes '"' rest
      match part with
      | [x] =>
        if x == '\n' then escaped_chars bytes fuel (tail.dropWhile continuation_space)
        else do
          let value ← simple_escapes.lookup x
          (escaped_chars bytes fuel tail).map (value :: ·)
      | [_, _] => escaped_chars bytes fuel (tail.dropWhile continuation_space)
      | [_, a, b] =>
        (escaped_chars bytes fuel tail).map (Char.ofNat (16 * lx_hex_value a + lx_hex_value b) :: ·)
      | _ => (escaped_chars bytes fuel tail).map (utf8_chars (hex_number (part.filter lx_hex)) ++ ·)

def bytes_of_chars (cs : List Char) : Bytes := cs.map fun c => UInt8.ofNat c.toNat

def string_lit (bytes : Bool) (text : List Char) : Lit :=
  if bytes then .LByteStr (bytes_of_chars text) else .LStr (bytes_of_chars text)

def literal_line_endings : List Char → List Char
  | '\r' :: '\n' :: cs => '\n' :: literal_line_endings cs
  | c :: cs => c :: literal_line_endings cs
  | [] => []

def read_literal_text (word : String) : Option Lit :=
  let text := word.toList
  let bytes := text.take 1 == ['b']
  match (if bytes then text.drop 1 else text) with
  | [] => none
  | q :: body =>
    if q == '"' || q == '\'' then do
      let chars ← escaped_chars bytes body.length (literal_line_endings body.dropLast)
      if q == '"' then some (string_lit bytes chars)
      else if bytes then match chars with
        | [c] => some (.LByte (UInt8.ofNat c.toNat))
        | _ => none
      else (utf8_scalar chars).map .LChar
    else if q == 'r' then
      let (hashes, contents) := lx_span (· == '#') body
      if lx_starts (· == '"') contents then
        some (string_lit bytes (literal_line_endings
          ((contents.drop 1).take (contents.length - hashes.length - 2))))
      else none
    else (decode_integer word).map fun (v, t) => .LInt v t

def read_lit : Lexeme → Option Lit
  | Atom NameTok "true" => some (.LBool true)
  | Atom NameTok "false" => some (.LBool false)
  | Atom LiteralTok s => read_literal_text s
  | Group Round [] => some .LUnit
  | _ => none

/-! ## Types -/

def read_lifetime (tab : Symtab) (t : Lexeme) : Option Lt := do
  let s ← ty_lifetime t
  if s == "static" then some .LtStatic else if s == "_" then some .LtAnon
  else (symbol tab s).map .LtNamed

def take_mut : List Lexeme → Mut × List Lexeme
  | Atom NameTok "mut" :: ts => (.Mut, ts)
  | ts => (.Shared, ts)

def named_type (s : String) (path : PathId) (args : List Ty) : Ty :=
  match args with
  | [] =>
    if s == "bool" then .TyBool else if s == "Self" then .TySelf
    else if s == "BigInt" then .TyBigInt else if s == "str" then .TyStr else if s == "char" then .TyChar
    else match int_types.lookup s with
      | some t => .TyInt t
      | none => .TyAdt (source_path path) []
  | [t] =>
    if s == "Box" then .TyContainer path .CBox t
    else if s == "Rc" then .TyContainer path .CRc t
    else if s == "PhantomData" then .TyContainer path .CPhantom t
    else .TyAdt (source_path path) [t]
  | _ => .TyAdt (source_path path) args

def qualified_type (names : List String) (path : PathId) (args : List Ty) : Ty :=
  match args with
  | [t] =>
    let segments := if names.take 1 == [""] then names.drop 1 else names
    if segments == ["std", "boxed", "Box"] then .TyContainer path .CBox t
    else if segments == ["std", "rc", "Rc"] then .TyContainer path .CRc t
    else if segments == ["std", "marker", "PhantomData"] then .TyContainer path .CPhantom t
    else .TyAdt (source_path path) args
  | _ => .TyAdt (source_path path) args

def path_type (tab : Symtab) (path : PathId) (args : List Ty) : Ty :=
  match path_names tab path with
  | [s] => named_type s path args
  | names => qualified_type names path args

/-- The operators in the length of an array, and how tightly they bind. -/
def length_operators : List (String × Bop × Nat) :=
  [("|", .OpBitOr, 1), ("^", .OpBitXor, 2), ("&", .OpBitAnd, 3), ("<<", .OpShl, 4), (">>", .OpShr, 4),
   ("+", .OpAdd, 5), ("-", .OpSub, 5), ("*", .OpMul, 6), ("/", .OpDiv, 6), ("%", .OpRem, 6)]

mutual

/-- The length of an array: numbers, constants, `f::<T>()`, `f(n)` and `n.f()` with operators and
casts, up to an operator that binds less tightly than `prec`. A number is `TyConst n`, the
path of a constant `TyAdt p []`. `type` reads a type. -/
def read_length (type : Reader Ty) (tab : Symtab) : Nat → Nat → Reader Ty
  | 0, _, _ => none
  | fuel + 1, prec, ts => do
    let all := whole (read_length type tab fuel 0)
    let (n, rest) ← match ts with
      | Atom LiteralTok n :: rest => match decode_integer n with
        | some (v, none) | some (v, some .Usize) => some (Ty.TyConst v.toNat, rest)
        | _ => none
      | Atom PunctTok "!" :: rest => (read_length type tab fuel 8 rest).map fun (n, r) => (.TyCalc .Not [n], r)
      | Group Round inner :: rest | Group Curly inner :: rest => (all inner).map (·, rest)
      | _ => do
        let (p, rest) ← read_path tab ts
        match rest with
        | Atom PunctTok "::" :: more => do
          let (args, more) ← ty_open_angles more
          let Group Round [] :: rest := more | none
          some (.TyCalc (.Of p) (← (ty_csv args).mapM (whole type)), rest)
        | Group Round args :: rest => some (.TyCalc (.Call p) (← (ty_csv args).mapM all), rest)
        | _ => some (.TyAdt (source_path p) [], rest)
    read_length_rest type tab fuel prec n rest

/-- The operators after `n`. -/
def read_length_rest (type : Reader Ty) (tab : Symtab) : Nat → Nat → Ty → Reader Ty
  | 0, _, _, _ => none
  | fuel + 1, prec, n, ts => match ts with
    | Atom NameTok "as" :: rest => do
      guard (prec ≤ 7)
      let (.TyInt i, rest) ← type rest | none
      read_length_rest type tab fuel prec (.TyCalc (.Cast i) [n]) rest
    | Atom PunctTok "." :: Atom NameTok s :: Group Round args :: rest => do
      let ns ← (ty_csv args).mapM (whole (read_length type tab fuel 0))
      read_length_rest type tab fuel prec (.TyCalc (.Method (← symbol tab s)) (n :: ns)) rest
    | Atom PunctTok s :: rest => match length_operators.lookup s with
      | some (op, p) =>
        if p < prec then some (n, ts)
        else do
          let (k, rest) ← read_length type tab fuel (p + 1) rest
          read_length_rest type tab fuel prec (.TyCalc (.Op op) [n, k]) rest
      | none => none
    | _ => some (n, ts)

end

/-- `extern "C"` before `fn` -/
def read_abi : Reader Abi
  | Atom NameTok "extern" :: Atom NameTok "fn" :: ts => some (.C, Atom NameTok "fn" :: ts)
  | Atom NameTok "extern" :: s :: ts =>
    ([Abi.Rust, .C, .CUnwind, .System, .SystemUnwind].find? fun abi =>
      read_lit s == some (.LStr (abi_name abi).toUTF8.toList)).map (·, ts)
  | ts => some (.Rust, ts)

/-- `fn` with the words before it, and whether `const` is one of them. -/
def read_fn_word : Reader (Bool × FnKind) := fun ts =>
  let take := fun (word : String) ts => if ty_starts (Atom NameTok word) ts then (true, ts.drop 1) else (false, ts)
  let (is_const, rest) := take "const" ts
  let (is_unsafe, rest) := take "unsafe" rest
  match read_abi rest with
  | some (abi, Atom NameTok "fn" :: more) => some ((is_const, ⟨is_unsafe, abi⟩), more)
  | _ => none

/-- A parameter in the type of a function without its name. -/
def skip_name : List Lexeme → List Lexeme
  | Atom NameTok s :: Atom PunctTok ":" :: ts => if s == "_" || decl_name s then ts else Atom NameTok s :: Atom PunctTok ":" :: ts
  | ts => ts

def callable_traits : List String := [some Mut.Shared, some .Mut, none].map callable_trait

/-- `+ 'a`, `+ Send` and the like after `dyn Fn(..)`: the lifetime. `Send` and `Sync` always hold. -/
def read_object_bounds (tab : Symtab) : Reader (Option Lt)
  | Atom PunctTok "+" :: t :: rest => do
    let (l, more) ← read_object_bounds tab rest
    match read_lifetime tab t with
    | some a => if l.isSome then none else some (some a, more)
    | none => if t == Atom NameTok "Send" || t == Atom NameTok "Sync" then some (l, more) else none
  | ts => some (none, ts)

/-- The bounds after `impl`, up to one without a `+` after it. `type` reads a type. -/
def read_impl_bounds (type : Reader Ty) (tab : Symtab) : Nat → Reader (List Bound)
  | 0, _ => none
  | fuel + 1, ts => do
    let (b, rest) ← match ts.head?.bind (read_lifetime tab), ts with
      | some l, _ => some (Bound.BLifetime l, ts.drop 1)
      | none, Atom PunctTok "?" :: Atom NameTok "Sized" :: more => some (.BMaybeSized, more)
      | none, Atom NameTok s :: Group Round args :: more =>
        if callable_traits.contains s then do
          let (t, more) ← type (Atom NameTok "dyn" :: Atom NameTok "Fn" :: Group Round args :: more)
          some (.BTrait [← symbol tab s] [t], more)
        else none
      | none, _ => do
        let (.TyAdt p args, more) ← type ts | none
        some (.BTrait p.written_path args, more)
    if ty_starts (ty_sym "+") rest then do
      let (bs, rest) ← read_impl_bounds type tab fuel (rest.drop 1)
      some (b :: bs, rest)
    else some ([b], rest)

def read_type : Nat → Symtab → Reader Ty
  | 0, _, _ => none
  | fuel + 1, tab, ts =>
    let types := fun args => (ty_csv args).mapM (whole (read_type fuel tab))
    let argument := fun us => match us with
      | [t] => match read_lifetime tab t with
        | some l => some (Ty.TyLifetime l)
        | none => whole (read_type fuel tab) us
      | _ => whole (read_type fuel tab) us
    let named := do
      let (p, r) ← read_path tab ts
      match ty_open_angles r with
      | none => some (path_type tab p [], r)
      | some (args, more) => ((ty_csv args).mapM argument).map fun us => (path_type tab p us, more)
    match ts with
    | Atom PunctTok s :: rest =>
      if s == "&" then
        let (l, tail) := match rest with
          | [] => (none, [])
          | t :: more => match read_lifetime tab t with
            | none => (none, rest)
            | some l => (some l, more)
        let (m, tail') := take_mut tail
        (read_type fuel tab tail').map fun (t, r) => (.TyRef l m t, r)
      else if s == "&&" then
        (read_type fuel tab (ty_sym "&" :: rest)).map fun (t, r) => (.TyRef none .Shared t, r)
      else if s == "!" then some (.TyNever, rest)
      else if s == "*" then match rest with
        | Atom NameTok "const" :: more => (read_type fuel tab more).map fun (t, r) => (.TyPtr .Shared t, r)
        | Atom NameTok "mut" :: more => (read_type fuel tab more).map fun (t, r) => (.TyPtr .Mut t, r)
        | _ => none
      else if s == "::" then named
      else none
    | Group Round args :: rest => (types args).map fun us => (match us with
        | [] => .TyUnit
        | [t] => if ty_parts (ty_sym ",") args == [args] then t else .TyTuple [t]
        | _ => .TyTuple us, rest)
    | Group Square args :: rest => match ty_parts (ty_sym ";") args with
      | [a] => (whole (read_type fuel tab) a).map fun t => (.TySlice t, rest)
      | [a, n] => do
        let t ← whole (read_type fuel tab) a
        match ← whole (read_length (read_type fuel tab) tab fuel 0) n with
        | .TyConst n => some (.TyArray t n, rest)
        | n => some (.TyArrayOf t n, rest)
      | _ => none
    -- A number for a parameter `const N: usize`; `{ N * 2 }` is allowed there, too.
    | Atom LiteralTok n :: rest => match decode_integer n with
      | some (v, none) | some (v, some .Usize) => some (.TyConst v.toNat, rest)
      | _ => none
    | Group Curly inner :: rest => (whole (read_length (read_type fuel tab) tab fuel 0) inner).map (·, rest)
    | Atom NameTok s :: rest =>
      if s == "_" then some (.TyInfer, rest)
      else if s == "dyn" then match rest with
        | Atom NameTok name :: Group Round args :: more => do
          guard (callable_traits.contains name)
          let params ← types args
          let (t, more) ← if ty_starts (ty_sym "->") more then read_type fuel tab (more.drop 1) else some (.TyUnit, more)
          let (l, more) ← read_object_bounds tab more
          some (dyn_callable (trait_mode name) (l.toList.map .TyLifetime ++ params) t, more)
        | _ => none
      else if s == "impl" then do
        let (bounds, more) ← read_impl_bounds (read_type fuel tab) tab fuel rest
        some (impl_type (← symbol tab "impl") bounds, more)
      else if let some ((false, k), Group Round args :: more) := read_fn_word ts then do
        let params ← (ty_csv args).mapM fun a => whole (read_type fuel tab) (skip_name a)
        if ty_starts (ty_sym "->") more then
          (read_type fuel tab (more.drop 1)).map fun (t, r) => (.TyFn k params t, r)
        else some (.TyFn k params .TyUnit, more)
      else named
    | _ => none

def split_plain (sep : Lexeme) : List Lexeme → List Lexeme × List Lexeme
  | [] => ([], [])
  | t :: ts =>
    if ty_same_atom sep t then ([], t :: ts)
    else
      let (a, b) := split_plain sep ts
      (t :: a, b)

def split_delimited (sep : Lexeme) : List Lexeme → List (List Lexeme)
  | [] => []
  | t :: ts =>
    let parts := split_delimited sep ts
    if ty_same_atom sep t then [] :: parts
    else match parts with
      | [] => [[t]]
      | p :: ps => (t :: p) :: ps

/-- `::<T, U>`, or nothing. -/
def generic_args (fuel : Nat) (tab : Symtab) : Reader (List Ty) := fun ts =>
  if ty_starts (ty_sym "::") ts then do
    let (args, rest) ← ty_open_angles (ts.drop 1)
    let tys ← (ty_csv args).mapM (whole (read_type fuel tab))
    some (tys, rest)
  else some ([], ts)

/-! ## Patterns -/

def read_pattern_integer : List Lexeme → Option Lit
  | [Atom LiteralTok word] => match read_literal_text word with
    | some (.LInt v t) => some (.LInt v t)
    | some (.LByte b) => some (.LByte b)
    | _ => none
  | [Atom PunctTok "-", Atom LiteralTok word] => (decode_integer word).map fun (v, t) => .LInt (-v) t
  | _ => none

def read_integer_range_pattern (ts : List Lexeme) : Option Pat :=
  let endpoint := fun xs =>
    if xs.isEmpty then some none else (read_pattern_integer xs).map some
  let range := fun lo kind hi => do
    let lower ← endpoint lo
    let upper ← endpoint hi
    some (Pat.PRange lower kind upper)
  match split_plain (ty_sym "..=") ts with
  | (lo, _ :: hi) => if hi.isEmpty then none else range lo .Closed hi
  | (_, []) => match split_plain (ty_sym "..") ts with
    | (lo, _ :: hi) => if lo.isEmpty && hi.isEmpty then none else range lo .HalfOpen hi
    | _ => none

/-- `..`, `x @ ..` or `mut x @ ..` in a slice pattern. -/
def read_rest (tab : Symtab) : List Lexeme → Option (Option Name × Mut)
  | [Atom PunctTok ".."] => some (none, .Shared)
  | [Atom NameTok x, Atom PunctTok "@", Atom PunctTok ".."] =>
    if decl_name x then (symbol tab x).map fun n => (some (.Raw n), .Shared) else none
  | [Atom NameTok "mut", Atom NameTok x, Atom PunctTok "@", Atom PunctTok ".."] =>
    if decl_name x then (symbol tab x).map fun n => (some (.Raw n), .Mut) else none
  | _ => none

/-- `mut x`, `ref x` or `ref mut x` -/
def read_binding (tab : Symtab) (ts : List Lexeme) : Option Pat :=
  let (make, rest) := match ts with
    | Atom NameTok "mut" :: rest => (some (Pat.PVar .Mut), rest)
    | Atom NameTok "ref" :: Atom NameTok "mut" :: rest => (some (.PByRef .Mut), rest)
    | Atom NameTok "ref" :: rest => (some (.PByRef .Shared), rest)
    | _ => (none, ts)
  match make, rest with
  | some make, [Atom NameTok s] => if decl_name s then (symbol tab s).map (make ∘ .Raw) else none
  | _, _ => none

def read_pattern : Nat → Symtab → List Lexeme → Option Pat
  | 0, _, _ => none
  | fuel + 1, tab, ts =>
    let parse := read_pattern fuel tab
    let alts := split_delimited (ty_sym "|") ts
    if alts.length > 1 then (alts.mapM parse).map .POr
    else match (read_integer_range_pattern ts).orElse fun _ => read_binding tab ts with
    | some p => some p
    | none => match ts with
      | [Atom NameTok s] =>
        if s == "_" then some .PWild
        else match read_lit (Atom NameTok s) with
          | some l => some (.PLit l)
          | none => (if decl_name s then symbol tab s else none).map .PRawIdent
      | [Group Round args] =>
        if args.isEmpty then some (.PLit .LUnit)
        else if ty_parts (ty_sym ",") args == [args] then parse args
        else ((ty_csv args).mapM parse).map .PTuple
      | [Group Square args] =>
        let parts := ty_csv args
        match parts.findIdx? fun part => (read_rest tab part).isSome with
        | none => (parts.mapM parse).map fun ps => .PSlice ps none []
        | some i => do
          let before ← (parts.take i).mapM parse
          let after ← (parts.drop (i + 1)).mapM parse
          some (.PSlice before (read_rest tab (parts.getD i [])) after)
      | Atom PunctTok s :: rest =>
        if s == "&" then
          let (m, more) := take_mut rest
          (parse more).map (.PRef m)
        else if s == "-" then (read_pattern_integer ts).map .PLit
        else if s == "::" then do
          let root ← symbol tab ""
          let rooted := fun (p : PathRef) => source_path (root :: p.written_path)
          let rooted_ctor := fun p => match p with
            | .PCtor p ps => some (Pat.PCtor (rooted p) ps)
            | .PStruct p fs all => some (.PStruct (rooted p) fs all)
            | _ => none
          match ← parse rest with
          | .PTyped (.TyAdt p us) q => (rooted_ctor q).map (.PTyped (.TyAdt (rooted p) us))
          | .PAssocUnit p us n => some (.PAssocUnit (rooted p) us n)
          | q => rooted_ctor q
        else none
      | [t] => (read_lit t).map .PLit
      | _ => match split_plain (ty_sym "@") ts with
        | (lhs, _ :: rhs) => do
          let p ← parse lhs
          let q ← parse rhs
          match p with
          | .PRawIdent n => some (.PAt .Shared (.Raw n) q)
          | .PVar m n => some (.PAt m n q)
          | _ => none
        | _ => do
          let (p, suffix) ← read_path tab ts
          let ctor := fun p more => match more with
          | [] => some (Pat.PCtor (source_path p) none)
          | [Group Round args] => ((ty_csv args).mapM parse).map fun ps => .PCtor (source_path p) (some ps)
          | [Group Curly args] =>
            let fields := ty_csv args
            let rest := fields.getLast? == some [ty_sym ".."]
            let field := fun tokens => match read_binding tab tokens with
              | some p => (whole (take_name tab) (tokens.drop (tokens.length - 1))).map (·, p)
              | none => do
              let (n, more) ← take_name tab tokens
              if more.isEmpty then some (n, Pat.PRawIdent n)
              else if ty_starts (ty_sym ":") more then (parse (more.drop 1)).map (n, ·)
              else none
            ((if rest then fields.dropLast else fields).mapM field).map fun fs =>
              .PStruct (source_path p) fs rest
          | _ => none
          let (us, tail) ← generic_args fuel tab suffix
          if us.isEmpty then ctor p suffix
          else
            let typed := .PTyped (.TyAdt (source_path p) us)
            if ty_starts (ty_sym "::") tail then do
              let (n, more) ← take_name tab (tail.drop 1)
              if more.isEmpty then some (.PAssocUnit (source_path p) us n) else (ctor (p ++ [n]) more).map typed
            else (ctor p tail).map typed

/-! ## Generics, `where` and signatures -/

def token_name (s : String) : Lexeme := Atom NameTok s

def after_token (t : Lexeme) (ts : List Lexeme) : Option (List Lexeme) :=
  if ty_starts t ts then some (ts.drop 1) else none

/-- Lean only: `Fn(A) -> B` is the bound `Fn` with the argument `dyn Fn(A) -> B`. -/
def read_bound (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option Bound :=
  let lifetime := match ts with
    | [t] => read_lifetime tab t
    | _ => none
  let callable : Option Bound := match ts with
    | Atom NameTok s :: Group Round args :: more =>
      if callable_traits.contains s then do
        let n ← symbol tab s
        (whole (read_type fuel tab) (token_name "dyn" :: token_name "Fn" :: Group Round args :: more)).map fun t =>
          .BTrait [n] [t]
      else none
    | _ => none
  match lifetime with
  | some l => some (.BLifetime l)
  | none => if ts == [ty_sym "?", token_name "Sized"] then some .BMaybeSized else callable.orElse fun _ => do
    let (p, r) ← read_path tab ts
    if r.isEmpty then some (.BTrait p [])
    else do
      let (args, tail) ← ty_open_angles r
      if tail.isEmpty then ((ty_csv args).mapM (whole (read_type fuel tab))).map (.BTrait p) else none

def read_bounds (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option (List Bound) :=
  (ty_parts (ty_sym "+") ts).mapM (read_bound fuel tab)

def read_gparam (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option Gparam :=
  match ts with
  | [Atom NameTok "const", n, Atom PunctTok ":", Atom NameTok "usize"] => (whole (take_name tab) [n]).map .GPConst
  | [t] => match read_lifetime tab t with
    | some l => some (.GPLifetime l)
    | none => (whole (take_name tab) ts).map fun n => .GPType n []
  | _ => do
    let (n, rest) ← take_name tab ts
    let rhs ← after_token (ty_sym ":") rest
    (read_bounds fuel tab rhs).map (.GPType n)

/-- A parameter with bounds that are not in it: `'b: 'a` is the parameter `'b`
and the predicate `'b: 'a`. -/
def read_bounded_gparam (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option (Gparam × Option Wpred) :=
  match ts with
  | t :: Atom PunctTok ":" :: bounds => match read_lifetime tab t with
    | some l => do
      let ls ← (ty_parts (ty_sym "+") bounds).mapM fun part => match part with
        | [b] => read_lifetime tab b
        | _ => none
      some (.GPLifetime l, some (.WLifetime l ls))
    | none => (read_gparam fuel tab ts).map (·, none)
  | _ => (read_gparam fuel tab ts).map (·, none)

/-- The parameters in angle brackets, and the bounds of lifetimes there. -/
def read_generics (fuel : Nat) (tab : Symtab) : Reader (List Gparam × List Wpred) := fun ts =>
  if ty_starts (ty_sym "<") ts then do
    let (args, rest) ← ty_open_angles ts
    let gs ← (ty_csv args).mapM (read_bounded_gparam fuel tab)
    some ((gs.map (·.1), gs.filterMap (·.2)), rest)
  else some (([], []), ts)

def read_where_pred (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option Wpred :=
  match ty_parts (ty_sym ":") ts with
  | [lhs, rhs] =>
    let lifetime := match lhs with
      | [v] => read_lifetime tab v
      | _ => none
    match lifetime with
    | some l => ((ty_parts (ty_sym "+") rhs).mapM fun part => match part with
        | [t] => read_lifetime tab t
        | _ => none).map (.WLifetime l)
    | none => do
      let t ← whole (read_type fuel tab) lhs
      (read_bounds fuel tab rhs).map (.WType t)
  | _ => none

def header_end : Lexeme → Bool
  | Group Curly _ => true
  | Atom PunctTok p => p == ";" || p == "="
  | _ => false

def read_where (fuel : Nat) (tab : Symtab) : Reader (List Wpred) := fun ts =>
  if ty_starts (token_name "where") ts then do
    let body := (ts.drop 1).takeWhile (!header_end ·)
    let rest := (ts.drop 1).dropWhile (!header_end ·)
    let ws ← (ty_csv body).mapM (read_where_pred fuel tab)
    if ws.isEmpty then none else some (ws, rest)
  else some ([], ts)

def read_param (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option (Pat × Ty) :=
  match ty_parts (ty_sym ":") ts with
  | [p, t] => do
    let lhs ← read_pattern fuel tab p
    let rhs ← whole (read_type fuel tab) t
    some (lhs, rhs)
  | _ => none

/-- `self`, `mut self`, `&'a mut self`, `self: T` and the like as a parameter
with a type. -/
def read_receiver (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option (Pat × Ty) := do
  let n ← symbol tab "self"
  match ts with
  | [Atom NameTok "self"] => some (.PRawIdent n, .TySelf)
  | [Atom NameTok "mut", Atom NameTok "self"] => some (.PVar .Mut (.Raw n), .TySelf)
  | Atom NameTok "self" :: Atom PunctTok ":" :: t => (whole (read_type fuel tab) t).map (.PRawIdent n, ·)
  | Atom NameTok "mut" :: Atom NameTok "self" :: Atom PunctTok ":" :: t =>
    (whole (read_type fuel tab) t).map (.PVar .Mut (.Raw n), ·)
  | Atom PunctTok "&" :: rest =>
    let (l, tail) := match rest with
      | t :: more => match read_lifetime tab t with
        | some l => (some l, more)
        | none => (none, rest)
      | [] => (none, [])
    match take_mut tail with
    | (m, [Atom NameTok "self"]) => some (.PRawIdent n, .TyRef l m .TySelf)
    | _ => none
  | _ => none

def read_params (fuel : Nat) (tab : Symtab) (args : List (List Lexeme)) : Option (List (Pat × Ty)) :=
  match args with
  | [] => some []
  | a :: rest => do
    let p ← (read_receiver fuel tab a).orElse fun _ => read_param fuel tab a
    let ps ← rest.mapM (read_param fuel tab)
    some (p :: ps)

def read_fn_sig (fuel : Nat) (tab : Symtab) : Reader FnSig := fun ts => do
  let (n, rest) ← take_name tab ts
  let ((ps, bounds), tail) ← read_generics fuel tab rest
  match tail with
  | Group Round args :: more => do
    let params ← read_params fuel tab (ty_csv args)
    let (ret, suffix) ← if ty_starts (ty_sym "->") more
      then (read_type fuel tab (more.drop 1)).map fun (t, r) => (some t, r)
      else some (none, more)
    let (ws, rest) ← read_where fuel tab suffix
    some ({ name := n, gparams := ps, args := params, ret := ret, preds := bounds ++ ws }, rest)
  | _ => none

/-- A signature with the words before it. -/
def read_signature (fuel : Nat) (tab : Symtab) : Reader FnSig := fun ts => do
  let ((is_const, k), rest) ← read_fn_word ts
  (read_fn_sig fuel tab rest).map fun (sig, r) => ({ sig with is_unsafe := k.unsf, is_const, abi := k.abi }, r)

end RustLight
