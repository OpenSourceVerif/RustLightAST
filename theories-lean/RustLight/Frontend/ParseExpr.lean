import RustLight.Frontend.Printer
import RustLight.Frontend.ParseItems

/-!
# Expressions, blocks and statements

`theories/frontend/parser/Parse_Expr.thy`. Lean only: `&raw`, `&&` as an operand,
`unsafe`, ranges, `[e; n]`, jumps as expressions, labels, `for`, `while let`,
`let else`, items in blocks, macros other than `panic!`. A
macro and `while let` are read as what they expand to.
-/

namespace RustLight
open Lexeme Delim LexKind

def expr_node (k : EKind) : Expr := .mk k none

def delimited_list {α} : Nat → Reader α → Reader (List α)
  | 0, _, ts => if ts.isEmpty then some ([], []) else none
  | k + 1, reader, ts =>
    if ts.isEmpty then some ([], [])
    else do
      let (item, rest) ← reader ts
      if ty_starts (ty_sym ",") rest then
        (delimited_list k reader (rest.drop 1)).map fun (xs, r) => (item :: xs, r)
      else some ([item], rest)

def field_expr (tab : Symtab) (parser : Reader Expr) : Reader (SymId × Expr) := fun ts => do
  let (name, rest) ← take_name tab ts
  if ty_starts (ty_sym ":") rest then (parser (rest.drop 1)).map fun (e, r) => ((name, e), r)
  else some ((name, expr_node (.EVar (.Raw name))), rest)

/-- A call. `Box::new`, `Rc::new` and `std::convert::identity` are recognised
by their path. -/
def call_node (tab : Symtab) (e : Expr) (args : List Expr) : EKind :=
  match e, args with
  | .mk (.EPath ref ts) _, [x] =>
    let name := path_names tab ref.written_path
    if [["std", "convert", "identity"], ["", "std", "convert", "identity"]].contains name
    then .EIdentity ref.written_path ts x
    else if !ts.isEmpty then .ECall e [] args
    else if [["Box", "new"], ["std", "boxed", "Box", "new"], ["", "std", "boxed", "Box", "new"]].contains name
    then .EBoxNew (some ref.written_path) x
    else if [["Rc", "new"], ["std", "rc", "Rc", "new"], ["", "std", "rc", "Rc", "new"]].contains name
    then .ERcNew (some ref.written_path) x
    else .ECall e [] args
  | _, _ => .ECall e [] args

def make_path_expr (p : PathId) (tys : List Ty) : Expr :=
  match p, tys with
  | [n], [] => expr_node (.EVar (.Raw n))
  | _, _ => expr_node (.EPath (source_path p) tys)

/-- The text of a format string that has no arguments: `{{` and `}}` are braces. -/
def format_text : Bytes → Option Bytes
  | 123 :: 123 :: rest => (format_text rest).map (123 :: ·)
  | 125 :: 125 :: rest => (format_text rest).map (125 :: ·)
  | 123 :: _ | 125 :: _ => none
  | b :: rest => (format_text rest).map (b :: ·)
  | [] => some []

/-- A path of the standard library as an expression. -/
def library_path (tab : Symtab) (names : List String) : Option Expr :=
  (("" :: names).mapM (symbol tab)).map fun p => expr_node (.EPath (source_path p) [])

/-- `panic!("..")`, and `panic!("{}", e)`, which is `panic_any(e.to_string())`. -/
def parse_panic (tab : Symtab) (parse : List Lexeme → Option Expr) (inner : List Lexeme) : Option EKind :=
  let call := fun names e => (library_path tab names).map fun f => EKind.ECall f [] [e]
  match ty_csv inner with
  | [] => if inner.isEmpty then some (.EPanic none) else none
  | [Atom LiteralTok word] :: args => do
    let .LStr bytes ← read_literal_text word | none
    match args with
    | [] => (format_text bytes).map fun text => .EPanic (some ⟨source_bytes word, text⟩)
    | [arg] => do
      guard (text_of_bytes bytes == "{}")
      let text ← call ["std", "string", "ToString", "to_string"] (expr_node (.EBorrow .Shared (← parse arg)))
      call ["std", "panic", "panic_any"] (expr_node text)
    | _ => none
  | _ => none

/-- Whether an expression begins here. Without `records` a `{` does not begin
one. -/
def starts_expression (records : Bool) : List Lexeme → Bool
  | Atom PunctTok s :: _ => ["-", "!", "*", "&", "&&", "|", "||", "<", "<<", "::", "..", "..="].contains s
  | Atom NameTok s :: _ => !["as", "else", "in"].contains s
  | Atom LiteralTok _ :: _ => true
  | Group Curly _ :: _ => records
  | Group _ _ :: _ => true
  | _ => false

/-- A label, or nothing. -/
def take_label (tab : Symtab) : List Lexeme → Option SymId × List Lexeme
  | t :: ts => match (ty_lifetime t).bind (symbol tab) with
    | some l => (some l, ts)
    | none => (none, t :: ts)
  | [] => (none, [])

/-! ## Macros -/

def panic_with (message : String) : Expr :=
  let literal := quoted_string (source_bytes ((message.replace "{" "{{").replace "}" "}}"))
  expr_node (.EPanic (some ⟨source_bytes literal, source_bytes message⟩))

def block_of (e : Expr) : Blk := .mk [] (some e)

/-- `if !c { panic!(..) }` -/
def panic_unless (c : Expr) (message : String) : Expr :=
  expr_node (.EIf (expr_node (.EUnOp .OpNot c)) (block_of (panic_with message)) none)

/-- The text `s` of an expression in the parentheses that are around all of its tokens. -/
def in_parentheses (s : String) : List Lexeme → String
  | [Group Round inner] => parens (in_parentheses s inner)
  | _ => s

/-- The expansion of a macro with its arguments as expressions, as in the
standard library. The values are not in the message of `assert_eq!`. `inner`: the tokens. -/
def expand_macro (tab : Symtab) (name : String) (inner : List Lexeme) (args : List Expr) : Option Expr :=
  let text := fun (e : Expr) => match e with
    | .mk (.ELit (.LStr bytes)) _ => (format_text bytes).map text_of_bytes
    | _ => none
  let fails := fun (what : String) => match args with
    | [] => some (panic_with what)
    | [m] => (text m).map fun m => panic_with (what ++ ": " ++ m)
    | _ => none
  let note := fun (m : List Expr) => match m with
    | [] => some ""
    | [m] => (text m).map (": " ++ ·)
    | _ => none
  let compare := fun (op : Bop) (what : String) (a b : Expr) (message : String) => do
    let l ← symbol tab "left_val"
    let r ← symbol tab "right_val"
    let value := fun n => expr_node (.EUnOp .OpDeref (expr_node (.EVar (.Raw n))))
    let test := expr_node (.EBinOp op (value l) (value r))
    let values := expr_node (.ETuple [expr_node (.EBorrow .Shared a), expr_node (.EBorrow .Shared b)])
    some (expr_node (.EMatch values
      [.mk (.PTuple [.PRawIdent l, .PRawIdent r]) none (panic_unless test ("assertion `left " ++ what ++ " right` failed" ++ message))]))
  match name, args with
  | "addr_of", [e] => some (expr_node (.EAddrOf .Shared e))
  | "addr_of_mut", [e] => some (expr_node (.EAddrOf .Mut e))
  | "unreachable", _ => fails "internal error: entered unreachable code"
  | "todo", _ => fails "not yet implemented"
  | "unimplemented", _ => fails "not implemented"
  | "assert", [c] | "debug_assert", [c] => 
    let condition := in_parentheses (expression_text tab 0 c) ((ty_csv inner).headD [])
    some (panic_unless c ("assertion failed: " ++ condition))
  | "assert", [c, m] | "debug_assert", [c, m] => (text m).map (panic_unless c)
  | "assert_eq", a :: b :: m | "debug_assert_eq", a :: b :: m => do compare .OpEq "==" a b (← note m)
  | "assert_ne", a :: b :: m | "debug_assert_ne", a :: b :: m => do compare .OpNe "!=" a b (← note m)
  | _, _ => none

/-- `vec![a, b]` and `vec![e; n]`, with the functions behind them. -/
def expand_vec (tab : Symtab) (parse : List Lexeme → Option Expr) (args : List Lexeme → Option (List Expr))
    (inner : List Lexeme) : Option Expr :=
  match split_plain (ty_sym ";") inner with
  | (e, _ :: n) => do
    let f ← library_path tab ["std", "vec", "from_elem"]
    some (expr_node (.ECall f [] [← parse e, ← parse n]))
  | _ => do
    let es ← args inner
    if es.isEmpty then (library_path tab ["std", "vec", "Vec", "new"]).map fun f => expr_node (.ECall f [] [])
    else (library_path tab ["std", "vec", "Vec", "from"]).map fun f =>
      expr_node (.ECall f [] [expr_node (.EArray es)])

/-! ## Conditions -/

def read_if_let (fuel : Nat) (tab : Symtab) (rhs : Reader Expr) : Reader (Pat × Expr) := fun ts => do
  let (lhs, tail) := split_plain (ty_sym "=") ts
  let p ← read_pattern fuel tab lhs
  let value ← after_token (ty_sym "=") tail
  (rhs value).map fun (e, rest) => ((p, e), rest)

def read_if_clause (fuel : Nat) (tab : Symtab) (rhs : Reader Expr) : Reader (Option Pat × Expr) := fun ts =>
  if ty_starts (token_name "let") ts then
    (read_if_let fuel tab rhs (ts.drop 1)).map fun ((p, e), r) => ((some p, e), r)
  else (rhs ts).map fun (e, r) => ((none, e), r)

def read_if_chain : Nat → Reader (Option Pat × Expr) → Reader (List (Option Pat × Expr))
  | 0, _, _ => none
  | k + 1, clause, ts => do
    let (c, rest) ← clause ts
    if ty_starts (ty_sym "&&") rest then
      (read_if_chain k clause (rest.drop 1)).map fun (cs, r) => (c :: cs, r)
    else some ([c], rest)

/-- The condition of an `if`. An `&&` outside parentheses separates the
clauses of a let chain. -/
def read_if_condition (fuel : Nat) (tab : Symtab) (condition clause_value : Reader Expr) :
    Reader (Blk → Option Expr → EKind) := fun ts =>
  let single : Option ((Blk → Option Expr → EKind) × List Lexeme) :=
    if ty_starts (token_name "let") ts then
      (read_if_let fuel tab condition (ts.drop 1)).map fun ((p, e), rest) => (.EIfLet p e, rest)
    else (condition ts).map fun (e, rest) => (.EIf e, rest)
  if ts.any (ty_same_atom (token_name "let")) then
    match read_if_chain (ts.length + 1) (read_if_clause fuel tab clause_value) ts with
    | some (cs, rest) =>
      if cs.length > 1 && cs.any (·.1.isSome) then some (.EIfLetChain cs, rest) else single
    | none => single
  else single

/-! ## Suffixes, closures and trait calls -/

def member_of (tab : Symtab) : Lexeme → Option Member
  | Atom NameTok n => if decl_name n then (symbol tab n).map .NamedField else none
  | Atom LiteralTok n => match decode_integer n with
    | some (i, none) => some (.TupleIdx i.toNat)
    | _ => none
  | _ => none

/-- The fields in `offset_of!(t, a.b)` -/
def read_members (tab : Symtab) : List Lexeme → Option (List Member)
  | [t] => (member_of tab t).map ([·])
  | t :: Atom PunctTok "." :: ts => do return (← member_of tab t) :: (← read_members tab ts)
  | _ => none

/-- The path before the name of a macro of the library is left out: `std::ptr::addr_of!`
is `addr_of!`. A path to another macro stays. -/
def skip_macro_path (ts : List Lexeme) : List Lexeme :=
  let rec split : List String → List Lexeme → Option (List String × String × List Lexeme)
    | path, Atom NameTok s :: Atom PunctTok "::" :: rest => split (path ++ [s]) rest
    | path, Atom NameTok s :: Atom PunctTok "!" :: rest => some (path, s, Atom NameTok s :: Atom PunctTok "!" :: rest)
    | _, _ => none
  match split [] (if ty_starts (ty_sym "::") ts then ts.drop 1 else ts) with
  | none | some ([], _, _) => ts
  | some (path, name, rest) =>
    let home := if ["addr_of", "addr_of_mut"].contains name then ["ptr"] else if name == "offset_of" then ["mem"] else []
    if path == home || path == "std" :: home || path == "core" :: home then rest else ts

/-- `1.0` is read by the lexer as three tokens; it is not a projection. -/
def tuple_index_receiver : Expr → Bool
  | .mk (.ELit (.LInt _ _)) _ => false
  | _ => true

def read_closure_param (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option (Pat × Option Ty) :=
  match ty_parts (ty_sym ":") ts with
  | [p] => (read_pattern fuel tab p).map (·, none)
  | [_, _] => (read_param fuel tab ts).map fun (p, t) => (p, some t)
  | _ => none

def read_closure_body (parse : Reader Expr) (ret : Option Ty) : Reader Expr := fun ts =>
  match ret with
  | none => parse ts
  | some _ => match ts with
    | Group Curly inner :: rest => (whole parse [Group Curly inner]).map (·, rest)
    | _ => none

def read_closure (fuel : Nat) (tab : Symtab) (parse : Reader Expr) (moved : Bool) : Reader Expr := fun ts => do
  let (raw, tail) ← if ty_starts (ty_sym "||") ts then some ([], ts.drop 1)
    else if ty_starts (ty_sym "|") ts then match split_plain (ty_sym "|") (ts.drop 1) with
      | (p, _ :: rest) => some (p, rest)
      | _ => none
    else none
  let args ← (ty_csv raw).mapM (read_closure_param fuel tab)
  let (ret, more) ← if ty_starts (ty_sym "->") tail
    then (read_type fuel tab (tail.drop 1)).map fun (t, r) => (some t, r)
    else some (none, tail)
  let (body, rest) ← read_closure_body parse ret more
  some (expr_node (.EClosure moved args ret body), rest)

/-- `<T as Trait>::f::<U>(args)`, also without the call, and `<T>::f`, which is the path `T::f` or, if `T` is not a
path, an empty one with the argument `T`. -/
def read_trait_call (fuel : Nat) (tab : Symtab) (args : Reader (List Expr)) : Reader Expr := fun ts => do
  let (head, after) ← ty_open_angles ts
  match ty_parts (token_name "as") head with
  | [t, tr] => do
    let target ← whole (read_type fuel tab) t
    let trait_path ← whole (read_path tab) tr
    let tail ← after_token (ty_sym "::") after
    let (name, rest) ← take_name tab tail
    let (tys, more) ← generic_args fuel tab rest
    match more with
    | Group Round body :: r =>
      (whole args body).map fun xs => (expr_node (.ETraitCall trait_path target name tys xs), r)
    | _ => some (expr_node (.ETraitPath trait_path target name tys), more)
  | [t] => do
    let t ← whole (read_type fuel tab) t
    let (name, rest) ← take_name tab (← after_token (ty_sym "::") after)
    match t with
    | .TyAdt p ts => some (if ts.isEmpty then make_path_expr (p.written_path ++ [name]) [] else expr_node (.EAssocPath p ts name), rest)
    | t => some (expr_node (.EAssocPath (source_path []) [t] name), rest)
  | _ => none

def expression_fuel (ts : List Lexeme) : Nat := 2 * ty_fuel ts

def starts_block_expression : List Lexeme → Bool
  | Group Curly _ :: _ => true
  | Atom NameTok s :: rest => ["if", "match", "loop", "while", "unsafe", "for"].contains s ||
      (s.startsWith "'" && ty_starts (ty_sym ":") rest)
  | _ => false

/-- An expression in the position of a statement or of the body of an arm: a
block expression ends there, unless a dot follows. -/
def read_statement_expr (prefix_reader : Reader Expr) (suffix : Expr → Reader Expr) : Reader Expr := fun ts => do
  let (e, rest) ← prefix_reader ts
  if starts_block_expression ts && !ty_starts (ty_sym ".") rest && !ty_starts (ty_sym "?") rest then some (e, rest) else suffix e rest

def unary_operator (s : String) : Option Uop :=
  [("-", Uop.OpNeg), ("!", .OpNot), ("*", .OpDeref)].lookup s

def assignment_operators : List String :=
  ["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="]

/-- `while let p = e { .. }`, by its expansion in the language reference:
`loop { if let p = e { .. } else { break; } }`. -/
def while_let (branch : Blk → Option Expr → EKind) (body : Blk) : EKind :=
  .ELoop (block_of (expr_node (branch body (some (expr_node (.EBlock (.mk [.SBreak] none)))))))

/-- The tokens of `let p = e else { .. }`: those before the `else`, and the
block. Before `else` there is no `}`. -/
def split_let_else (ts : List Lexeme) : Option (List Lexeme × List Lexeme) :=
  match ts.reverse with
  | Group Curly _ :: Atom NameTok "else" :: Group Curly _ :: _ => none
  | Group Curly body :: Atom NameTok "else" :: before => some (before.reverse, body)
  | _ => none

/-- An item that is not a function without attributes begins here. -/
def starts_item (ts : List Lexeme) : Bool :=
  match ts with
  | Atom PunctTok "#" :: Group Square _ :: _ => true
  | Atom NameTok "unsafe" :: Atom NameTok s :: _ => ["impl", "trait"].contains s
  | Atom NameTok "union" :: Atom NameTok s :: _ => s != "as"
  | Atom NameTok "macro_rules" :: Atom PunctTok "!" :: _ => true
  | Atom NameTok s :: _ => ["struct", "enum", "impl", "type", "use", "trait", "mod", "pub"].contains s ||
      (["static", "const"].contains s && (read_fn_word ts).isNone && !(ts matches _ :: Group Curly _ :: _))
  | _ => false

/-- An item as a statement. In a block `mod n;` is an error, and is left out for
`Elab/Blocks.lean`. -/
def item_stmt : Item → Option Stmt
  | .IFn f => some (.SLocalFn f)
  | .IMod _ _ none | .IAttributed _ (.IMod _ _ none) => none
  | i => some (.SLocalItem i)

def add_stmt (s : Stmt) (b : Option Blk) : Option Blk := b.map fun b => .mk (s :: b.stmts) b.tail

mutual

/-- `records` says whether a struct literal may stand here; `context_prec` is
the lowest precedence that is still part of the expression. -/
def read_expr (fuel : Nat) (tab : Symtab) (records : Bool) (context_prec : Nat) (ts : List Lexeme) :
    Option (Expr × List Lexeme) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let (lhs, tail) ← read_prefix fuel tab records ts
    read_suffix fuel tab records context_prec lhs tail
termination_by structural fuel

def read_prefix (fuel : Nat) (tab : Symtab) (records : Bool) (ts : List Lexeme) :
    Option (Expr × List Lexeme) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let ts := skip_macro_path ts
    let expression := fun us => read_expr fuel tab true 0 us
    let condition := fun us => read_expr fuel tab false 0 us
    let args := fun (body : List Lexeme) => whole (delimited_list (body.length + 1) expression) body
    let block := fun us => read_rust_block fuel tab us
    let path_value := fun (tokens : List Lexeme) => do
      let (p, more) ← read_path tab tokens
      let (tys, rest) ← generic_args (ty_fuel ts) tab more
      let assoc := if !tys.isEmpty && ty_starts (ty_sym "::") rest then take_name tab (rest.drop 1) else none
      let plain := (assoc.elim (make_path_expr p tys) fun (n, _) => expr_node (.EAssocPath (source_path p) tys n))
      let (p, rest) := assoc.elim (p, rest) fun (n, tail) => (p ++ [n], tail)
      match rest with
        | Group Curly fields :: tail =>
          if records then do
            let field := fun us => match us with
              | Atom PunctTok ".." :: more => (expression more).map fun (e, r) => ((BASE_FIELD, e), r)
              | _ => field_expr tab expression us
            let fs ← whole (delimited_list (fields.length + 1) field) fields
            guard (!fs.dropLast.any (·.1 == BASE_FIELD))
            some (expr_node (.EStruct (source_path p) tys fs), tail)
          else some (plain, rest)
        | _ => some (plain, rest)
    match ts with
    | [] => none
    | t :: rest => match read_lit t with
      | some l => some (expr_node (.ELit l), rest)
      | none => match t with
        | Group Round inner => do
          let es ← args inner
          let tuple := inner.getLast? == some (ty_sym ",")
          match es with
          | [x] => some (if tuple then expr_node (.ETuple [x]) else x, rest)
          | _ => some (expr_node (.ETuple es), rest)
        | Group Square inner => match split_plain (ty_sym ";") inner with
          | (e, _ :: n) => do
            let x ← whole expression e
            match ← whole (read_length (read_type (ty_fuel n) tab) tab (ty_fuel n) 0) n with
            | .TyConst n => some (expr_node (.ERepeat x n), rest)
            | n => some (expr_node (.ERepeatOf x n), rest)
          | _ => (args inner).map fun es => (expr_node (.EArray es), rest)
        | Group Curly inner => (block inner).map fun b => (expr_node (.EBlock b), rest)
        | Atom NameTok s =>
          if s == "if" then do
            let (branch, more) ← read_if_condition (ty_fuel ts) tab condition
              (fun us => read_expr fuel tab false ((write_operator .OpAnd).2 + 1) us) rest
            let (body, after) ← take_block more
            let yes ← block body
            let (alt, rest) ← read_if_else fuel tab after
            some (expr_node (branch yes alt), rest)
          else if s == "match" then do
            let (e, more) ← condition rest
            let (body, after) ← take_block more
            let arms ← read_arms fuel tab body
            some (expr_node (.EMatch e arms), after)
          else if s == "while" && (rest.takeWhile fun t => !header_end t || t == ty_sym "=").any
              (ty_same_atom (token_name "let")) then do
            let (branch, more) ← read_if_condition (ty_fuel ts) tab condition
              (fun us => read_expr fuel tab false ((write_operator .OpAnd).2 + 1) us) rest
            let (body, after) ← take_block more
            let b ← block body
            some (expr_node (while_let branch b), after)
          else if s == "while" then do
            let (c, more) ← condition rest
            let (body, after) ← take_block more
            let b ← block body
            some (expr_node (.EWhile c b), after)
          else if s == "loop" then do
            let (body, after) ← take_block rest
            let b ← block body
            some (expr_node (.ELoop b), after)
          else if s == "for" then do
            let (lhs, tail) := split_plain (token_name "in") rest
            let p ← read_pattern (ty_fuel ts) tab lhs
            let (e, more) ← condition (tail.drop 1)
            let (body, after) ← take_block more
            let b ← block body
            some (expr_node (.EFor p e b), after)
          else if s == "unsafe" then do
            let (body, after) ← take_block rest
            let b ← block body
            some (expr_node (.EUnsafe b), after)
          else if s == "const" then do
            let (body, after) ← take_block rest
            let b ← block body
            some (expr_node (.EConst b), after)
          else if s.startsWith "'" then do
            let (label, more) := take_label tab ts
            let l ← label
            let tail ← after_token (ty_sym ":") more
            if starts_block_expression tail then
              (read_prefix fuel tab records tail).map fun (e, r) => (expr_node (.ELabeled l e), r)
            else none
          else if s == "continue" then
            let (l, more) := take_label tab rest
            some (expr_node (.EContinue l), more)
          else if s == "break" then
            let (l, more) := take_label tab rest
            if starts_expression records more then
              (read_expr fuel tab records 0 more).map fun (e, r) => (expr_node (.EBreak l (some e)), r)
            else some (expr_node (.EBreak l none), more)
          else if s == "return" then
            if starts_expression records rest then
              (read_expr fuel tab records 0 rest).map fun (e, r) => (expr_node (.EReturn (some e)), r)
            else some (expr_node (.EReturn none), rest)
          else if s == "move" then read_closure (ty_fuel ts) tab expression true rest
          else if s == "panic" && ty_starts (ty_sym "!") rest then match rest.drop 1 with
            | Group Round inner :: after => (parse_panic tab (whole expression) inner).map fun k => (expr_node k, after)
            | _ => none
          else if ty_starts (ty_sym "!") rest then match rest.drop 1 with
            | Group _ inner :: after =>
              if s == "vec" then (expand_vec tab (whole expression) args inner).map (·, after)
              else if s == "matches" then do
                let (e, more) ← expression inner
                let (lhs, guard) := split_plain (token_name "if") (← after_token (ty_sym ",") more)
                let p ← read_pattern (ty_fuel ts) tab lhs
                let g ← if guard.isEmpty then some none else (whole expression (guard.drop 1)).map some
                let bool := fun b => expr_node (.ELit (.LBool b))
                some (expr_node (.EMatch e [.mk p g (bool true), .mk .PWild none (bool false)]), after)
              else if s == "offset_of" then match ty_csv inner with
                | [t, fs] => do
                  some (expr_node (.EOffsetOf (← whole (read_type (ty_fuel ts) tab) t) (← read_members tab fs)), after)
                | _ => none
              else do
                let es ← args inner
                (expand_macro tab s inner es).map (·, after)
            | _ => none
          else path_value ts
        | Atom PunctTok s =>
          if s == "|" || s == "||" then read_closure (ty_fuel ts) tab expression false ts
          else if s == "<" || s == "<<" then
            read_trait_call (ty_fuel ts) tab (delimited_list (ty_fuel ts) expression) ts
          else match unary_operator s with
            | some u => (read_expr fuel tab records unary_precedence rest).map fun (e, r) =>
                (expr_node (.EUnOp u e), r)
            | none =>
              if s == "&" || s == "&&" then
                let outer := fun (e : Expr) => if s == "&&" then expr_node (.EBorrow .Shared e) else e
                let raw := match rest with
                  | Atom NameTok "raw" :: Atom NameTok "const" :: more => some (Mut.Shared, more)
                  | Atom NameTok "raw" :: Atom NameTok "mut" :: more => some (Mut.Mut, more)
                  | _ => none
                match raw with
                | some (m, more) => (read_expr fuel tab records unary_precedence more).map fun (e, r) =>
                    (outer (expr_node (.EAddrOf m e)), r)
                | none =>
                  let (m, more) := take_mut rest
                  (read_expr fuel tab records unary_precedence more).map fun (e, r) =>
                    (outer (expr_node (.EBorrow m e)), r)
              else if s == "::" then path_value ts
              else if s == ".." || s == "..=" then
                let kind := if s == ".." then RangeK.HalfOpen else .Closed
                if starts_expression records rest then
                  (read_expr fuel tab records (range_precedence + 1) rest).map fun (e, r) =>
                    (expr_node (.ERange none (some e) kind), r)
                else if s == ".." then some (expr_node (.ERange none none kind), rest)
                else none
              else none
        | _ => none
termination_by structural fuel

def read_suffix (fuel : Nat) (tab : Symtab) (records : Bool) (context_prec : Nat) (lhs : Expr)
    (ts : List Lexeme) : Option (Expr × List Lexeme) :=
  match fuel with
  | 0 => some (lhs, ts)
  | fuel + 1 =>
    let next := fun e us => read_suffix fuel tab records context_prec e us
    let args := fun (body : List Lexeme) =>
      whole (delimited_list (body.length + 1) (fun us => read_expr fuel tab true 0 us)) body
    match ts with
    | Group Round body :: rest =>
      if context_prec ≤ postfix_precedence then do
        let values ← args body
        next (expr_node (call_node tab lhs values)) rest
      else some (lhs, ts)
    | Group Square index :: rest =>
      if context_prec ≤ postfix_precedence then do
        let e ← whole (fun us => read_expr fuel tab true 0 us) index
        next (expr_node (.EIndex lhs e)) rest
      else some (lhs, ts)
    | Atom PunctTok s :: rest =>
      if s == "." && context_prec ≤ postfix_precedence then match rest with
        | t :: more => match member_of tab t with
          | some (.NamedField m) => do
            let (tys, after) ← generic_args (ty_fuel ts) tab more
            match after with
            | Group Round body :: tail => do
              let values ← args body
              next (expr_node (.EMethod lhs m tys values none)) tail
            | _ => if tys.isEmpty then next (expr_node (.EField lhs (.NamedField m))) after else none
          | some (.TupleIdx idx) =>
            if tuple_index_receiver lhs then next (expr_node (.EField lhs (.TupleIdx idx))) more else none
          | none => none
        | _ => none
      else if s == "?" && context_prec ≤ postfix_precedence then next (expr_node (.ETry lhs)) rest
      else if context_prec ≤ range_precedence && (s == ".." || s == "..=") then
        let kind := if s == ".." then RangeK.HalfOpen else .Closed
        if starts_expression records rest then do
          let (hi, after) ← read_expr fuel tab records (range_precedence + 1) rest
          next (expr_node (.ERange (some lhs) (some hi) kind)) after
        else if s == ".." then next (expr_node (.ERange (some lhs) none kind)) rest
        else none
      else if context_prec ≤ 1 && assignment_operators.contains s then do
        let (rhs, after) ← read_expr fuel tab records 1 rest
        if s == "=" then next (expr_node (.EAssign lhs rhs)) after
        else do
          let (b, _) ← read_operator (s.dropEnd 1).copy
          next (expr_node (.EAssignOp b lhs rhs)) after
      else match read_operator s with
        | some (b, p) =>
          if context_prec ≤ p then do
            let (rhs, after) ← read_expr fuel tab records (p + 1) rest
            next (expr_node (.EBinOp b lhs rhs)) after
          else some (lhs, ts)
        | none => some (lhs, ts)
    | Atom NameTok s :: rest =>
      if s == "as" && context_prec ≤ cast_precedence then do
        let (t, after) ← read_type (ty_fuel ts) tab rest
        next (expr_node (.ECast lhs t)) after
      else some (lhs, ts)
    | _ => some (lhs, ts)
termination_by structural fuel

def read_rust_block (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option Blk :=
  match fuel with
  | 0 => if ts.isEmpty then some (.mk [] none) else none
  | fuel + 1 =>
    let parse := fun us => read_expr fuel tab true 0 us
    let statement_end := split_plain (ty_sym ";")
    match ts with
    | [] => some (.mk [] none)
    | t :: rest =>
      if t == ty_sym ";" then read_rust_block fuel tab rest
      else if t == token_name "let" then do
        let (binding_tokens, tail) := statement_end rest
        let more ← after_token (ty_sym ";") tail
        let otherwise := split_let_else binding_tokens
        let binding_tokens := (otherwise.map (·.1)).getD binding_tokens
        let (left, rhs) := split_plain (ty_sym "=") binding_tokens
        let (p, annotation) := split_plain (ty_sym ":") left
        let pat ← read_pattern (ty_fuel ts) tab p
        let ty ← if annotation.isEmpty then some none
          else (whole (read_type (ty_fuel ts) tab) (annotation.drop 1)).map some
        let init ← if rhs.isEmpty then some none else (whole parse (rhs.drop 1)).map some
        match otherwise with
        | none => add_stmt (.SLet pat ty init) (read_rust_block fuel tab more)
        | some (_, body) => do
          let els ← read_rust_block fuel tab body
          add_stmt (.SLetElse pat ty (← init) els) (read_rust_block fuel tab more)
      else if t == token_name "return" then do
        let (value, tail) := statement_end rest
        let e ← if value.isEmpty then some none else (whole parse value).map some
        add_stmt (.SReturn e) (read_rust_block fuel tab (tail.drop 1))
      else if (t == token_name "break" || t == token_name "continue") &&
          (rest.isEmpty || ty_starts (ty_sym ";") rest) then do
        let more ← if rest.isEmpty then some [] else after_token (ty_sym ";") rest
        add_stmt (if t == token_name "break" then .SBreak else .SContinue) (read_rust_block fuel tab more)
      else if starts_item ts then do
        let (item, more) ← read_item_with parse (fun us => read_rust_block fuel tab us) (ty_fuel ts) tab ts
        add_stmt (← item_stmt item) (read_rust_block fuel tab more)
      else if (read_fn_word ts).isSome then do
        let (sig, tail) ← read_signature (ty_fuel ts) tab ts
        let (body, more) ← take_block tail
        let b ← read_rust_block fuel tab body
        add_stmt (.SLocalFn (.mk [] .Priv sig b)) (read_rust_block fuel tab more)
      else do
        let (e, tail) ← read_statement_expr (fun us => read_prefix fuel tab true us)
          (fun e us => read_suffix fuel tab true 0 e us) ts
        if tail.isEmpty then some (.mk [] (some e))
        else if ty_starts (ty_sym ";") tail then
          add_stmt (.SExpr e true) (read_rust_block fuel tab (tail.drop 1))
        else if block_expression e then add_stmt (.SExpr e false) (read_rust_block fuel tab tail)
        else none
termination_by structural fuel

def read_if_else (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option (Option Expr × List Lexeme) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if ty_starts (token_name "else") ts then match ts.drop 1 with
      | Group Curly body :: rest =>
        (read_rust_block fuel tab body).map fun b => (some (expr_node (.EBlock b)), rest)
      | more =>
        if ty_starts (token_name "if") more then
          (read_prefix fuel tab true more).map fun (e, r) => (some e, r)
        else none
    else some (none, ts)
termination_by structural fuel

def read_arms (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option (List Arm) :=
  match fuel with
  | 0 => if ts.isEmpty then some [] else none
  | fuel + 1 =>
    if ts.isEmpty then some []
    else do
      let (head, after) := split_plain (ty_sym "=>") ts
      let rhs ← after_token (ty_sym "=>") after
      let (lhs, guard) := split_plain (token_name "if") head
      let p ← read_pattern (ty_fuel ts) tab (if ty_starts (ty_sym "|") lhs then lhs.drop 1 else lhs)
      let g ← if guard.isEmpty then some none
        else (whole (fun us => read_expr fuel tab true 0 us) (guard.drop 1)).map some
      let (e, tail) ← read_statement_expr (fun us => read_prefix fuel tab true us)
        (fun e us => read_suffix fuel tab true 0 e us) rhs
      let more ← if tail.isEmpty then some []
        else if ty_starts (ty_sym ",") tail then some (tail.drop 1)
        else if block_expression e then some tail
        else none
      (read_arms fuel tab more).map (.mk p g e :: ·)
termination_by structural fuel

end

def read_item (fuel : Nat) (tab : Symtab) : Reader Item :=
  read_item_with (fun ts => read_expr (expression_fuel ts) tab true 0 ts)
    (fun ts => read_rust_block (expression_fuel ts) tab ts) fuel tab

end RustLight
