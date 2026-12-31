import RustLight.Frontend.ExprPrecedence

/-!
# Printer

`theories/frontend/printer/Printer.thy`: the syntax tree as Rust source. What is
printed is read back as the same tree.
-/

namespace RustLight

def comma_join (ss : List String) : String := ", ".intercalate ss

def enclosure (left right text : String) : String := left ++ text ++ right

def parens (s : String) : String := enclosure "(" ")" s

def tuple_text : List String → String
  | [s] => parens (s ++ ",")
  | ss => parens (comma_join ss)

def braces (s : String) : String := if s.isEmpty then "{}" else "{ " ++ s ++ " }"

def text_of_bytes (bs : Bytes) : String := String.ofList (source_chars bs)

def name_text (tab : Symtab) (n : SymId) : String := text_of_bytes ((spelling tab n).getD [])

def path_text (tab : Symtab) (p : PathId) : String := "::".intercalate (p.map (name_text tab))

def optional_text {α} (pre : String) (f : α → String) : Option α → String
  | none => ""
  | some y => pre ++ f y

def integer_type_text (t : IntTy) : String :=
  match int_types.find? (·.2 == t) with
  | some (s, _) => s
  | none => ""

def vis_text : Vis → String
  | .Priv => ""
  | .Pub => "pub "
  | .PubCrate => "pub(crate) "

def mut_text : Mut → String
  | .Shared => ""
  | .Mut => "mut "

def lifetime_text (tab : Symtab) : Lt → String
  | .LtStatic => "'static"
  | .LtAnon => "'_"
  | .LtNamed n => "'" ++ name_text tab n

def ident_text (tab : Symtab) : Name → String
  | .Raw s | .Local s _ | .Global s _ => name_text tab s
  | .Gen n => s!"__rustlight_gen_{n}"

def angles (xs : List String) : String := if xs.isEmpty then "" else enclosure "<" ">" (comma_join xs)

/-! ## Types -/

/-- The type ends with bounds, so that it is in parentheses after a `&` or a `*`. -/
def ends_in_bounds (tab : Symtab) : Ty → Bool
  | .TyAdt p ts => path_names tab p.written_path == ["impl"] && ts.length > 1
  | .TyDynFn args _ => args.any (· matches .TyLifetime _)
  | _ => false

def in_pointer (tab : Symtab) (t : Ty) (text : String) : String := if ends_in_bounds tab t then parens text else text

def library_type_text (k : LibTy) : String := "::" ++ "::".intercalate (library_type_path k)

mutual

def type_text (tab : Symtab) : Ty → String
  | .TyUnit => "()"
  | .TyBool => "bool"
  | .TyChar => "char"
  | .TyInt t => integer_type_text t
  | .TyBigInt => "BigInt"
  | .TyStr => "str"
  | .TyNever => "!"
  | .TyTuple ts => tuple_text (types_text tab ts)
  | .TyRef l m t => "&" ++ (match l with
      | none => ""
      | some l => lifetime_text tab l ++ " ") ++ mut_text m ++ in_pointer tab t (type_text tab t)
  | .TyBox t => "::std::boxed::Box" ++ angles [type_text tab t]
  | .TyRc t => "::std::rc::Rc" ++ angles [type_text tab t]
  | .TyCalls _ | .TyCode _ => ""
  | .TyDynFn args ret =>
    "dyn " ++ callable_trait (callable_mode args) ++
      parens (comma_join ((types_text tab args).drop (args.length - (callable_args args).length))) ++ " -> " ++ type_text tab ret ++
      String.join (args.map fun t => match t with
        | .TyLifetime l => " + " ++ lifetime_text tab l
        | _ => "")
  | .TyFn k args ret => fn_words k ++ parens (comma_join (types_text tab args)) ++ " -> " ++
      type_text tab ret
  | .TyPhantom t => "::std::marker::PhantomData" ++ angles [type_text tab t]
  | .TyContainer p _ t => path_text tab p ++ angles [type_text tab t]
  | .TyAdt p ts => match path_names tab p.written_path, ts with
    | ["impl"], ts => "impl " ++ " + ".intercalate ((types_text tab ts).map fun s => if s == "_" then "?Sized" else s)
    | ["Fn"], [.TyDynFn args ret] | ["FnMut"], [.TyDynFn args ret] | ["FnOnce"], [.TyDynFn args ret] =>
      path_text tab p.written_path ++ parens (comma_join (types_text tab args)) ++ " -> " ++ type_text tab ret
    | _, ts => path_text tab p.written_path ++ angles (types_text tab ts)
  | .TySlice t => enclosure "[" "]" (type_text tab t)
  | .TyArray t n => enclosure "[" "]" (type_text tab t ++ "; " ++ toString n)
  | .TyVar v => name_text tab v
  | .TySelf => "Self"
  | .TyInfer => "_"
  | .TyPtr m t => (if m == .Mut then "*mut " else "*const ") ++ in_pointer tab t (type_text tab t)
  | .TyLib .Layout _ => library_type_text .Layout
  | .TyLib k t => library_type_text k ++ angles [type_text tab t]
  | .TyLifetime l => lifetime_text tab l
  | .TyArrayOf t n => enclosure "[" "]" (type_text tab t ++ "; " ++ type_text tab n)
  | .TyConst n => toString n
  | .TyArrayVar t v => enclosure "[" "]" (type_text tab t ++ "; " ++ name_text tab v)
  | .TyCalc f ts => "{ " ++ (match f, types_text tab ts with
      | .Op op, [a, b] => parens a ++ " " ++ (write_operator op).1 ++ " " ++ parens b
      | .Not, [a] => "!" ++ parens a
      | .Cast i, [a] => parens a ++ " as " ++ integer_type_text i
      | .Of p, us => path_text tab p ++ "::" ++ angles us ++ "()"
      | .Call p, es => path_text tab p ++ parens (comma_join es)
      | .Method n, a :: es => parens a ++ "." ++ name_text tab n ++ parens (comma_join es)
      | _, _ => "") ++ " }"

def types_text (tab : Symtab) : List Ty → List String
  | [] => []
  | t :: ts => type_text tab t :: types_text tab ts

end

/-! ## Literals -/

def hex_digit (n : Nat) : Char := Nat.digitChar n

def escaped_char (bytes : Bool) (quote c : Char) : String :=
  let n := c.toNat
  if c == quote || c == '\\' then String.ofList ['\\', c]
  else if n == 10 then "\\n" else if n == 13 then "\\r" else if n == 9 then "\\t" else if n == 0 then "\\0"
  else if n < 32 || n == 127 || (bytes && n ≥ 128)
  then String.ofList ['\\', 'x', hex_digit (n / 16), hex_digit (n % 16)]
  else c.toString

def quoted_bytes (bytes : Bool) (q : Char) (bs : Bytes) : String :=
  q.toString ++ String.join ((source_chars bs).map (escaped_char bytes q)) ++ q.toString

/-- The characters that change the direction of text, which rustc wants
escaped in a string: the second and third byte, the first being `E2`. -/
def text_direction_escapes : List ((Nat × Nat) × String) :=
  [((0x80, 0xAA), "202a"), ((0x80, 0xAB), "202b"), ((0x80, 0xAC), "202c"), ((0x80, 0xAD), "202d"),
   ((0x80, 0xAE), "202e"), ((0x81, 0xA6), "2066"), ((0x81, 0xA7), "2067"), ((0x81, 0xA8), "2068"),
   ((0x81, 0xA9), "2069")]

def escaped_string_content : List Char → String
  | a :: b :: c :: rest =>
    match (if a.toNat == 0xE2 then text_direction_escapes.lookup (b.toNat, c.toNat) else none) with
    | some digits => "\\u{" ++ digits ++ "}" ++ escaped_string_content rest
    | none => escaped_char false '"' a ++ escaped_string_content (b :: c :: rest)
  | s => String.join (s.map (escaped_char false '"'))

def quoted_string (bs : Bytes) : String := "\"" ++ escaped_string_content (source_chars bs) ++ "\""

def literal_text : Lit → String
  | .LUnit => "()"
  | .LBool b => if b then "true" else "false"
  | .LInt n t => toString n ++ optional_text "" integer_type_text t
  | .LChar n =>
    if n < 128 then quoted_bytes false '\'' [UInt8.ofNat n]
    else "'\\u{" ++ String.ofList (Nat.toDigits 16 n) ++ "}'"
  | .LByte b => "b" ++ quoted_bytes true '\'' [b]
  | .LStr bs => quoted_string bs
  | .LByteStr bs => "b" ++ quoted_bytes true '"' bs

def turbofish (tab : Symtab) (ts : List Ty) : String :=
  if ts.isEmpty then "" else "::" ++ angles (types_text tab ts)

def assoc_path_text (tab : Symtab) (p : PathRef) (ts : List Ty) (n : SymId) : String :=
  (if p.written_path.isEmpty then angles (types_text tab ts) else path_text tab p.written_path ++ turbofish tab ts) ++
    "::" ++ name_text tab n

/-- The path `p` with the type arguments `ts` after `q`, with which it begins. -/
def typed_path_text (tab : Symtab) (q : PathRef) (ts : List Ty) (p : PathRef) : String :=
  path_text tab q.written_path ++ turbofish tab ts ++
    String.join ((p.written_path.drop q.written_path.length).map ("::" ++ name_text tab ·))

/-! ## Patterns -/

mutual

def pattern_text_in (tab : Symtab) (nested : Bool) : Pat → String
  | .PWild => "_"
  | .PRawIdent n => name_text tab n
  | .PVar m x => mut_text m ++ ident_text tab x
  | .PByRef m x => "ref " ++ mut_text m ++ ident_text tab x
  | .PAt m x p => mut_text m ++ ident_text tab x ++ " @ " ++ parens (pattern_text_in tab false p)
  | .PLit l => literal_text l
  | .PRef m p => "&" ++ mut_text m ++ parens (pattern_text_in tab false p)
  | .PTuple ps => tuple_text (patterns_text tab false ps)
  | .PAssocUnit p ts n => assoc_path_text tab p ts n
  | .PCtor p none => path_text tab p.written_path
  | .PCtor p (some ps) => path_text tab p.written_path ++ parens (comma_join (patterns_text tab false ps))
  | .PStruct p fs rest => path_text tab p.written_path ++ " " ++
      braces (comma_join (field_patterns_text tab fs ++ if rest then [".."] else []))
  | .PTyped (.TyAdt q ts) (.PCtor p none) => typed_path_text tab q ts p
  | .PTyped (.TyAdt q ts) (.PCtor p (some ps)) =>
    typed_path_text tab q ts p ++ parens (comma_join (patterns_text tab false ps))
  | .PTyped (.TyAdt q ts) (.PStruct p fs rest) => typed_path_text tab q ts p ++ " " ++
      braces (comma_join (field_patterns_text tab fs ++ if rest then [".."] else []))
  | .PTyped _ p => pattern_text_in tab nested p
  | .POr ps =>
    let alternatives := " | ".intercalate (patterns_text tab true ps)
    if nested then parens alternatives else alternatives
  | .PRange lo kind hi => optional_text "" literal_text lo ++
      (match kind with
        | .HalfOpen => ".."
        | .Closed => "..=") ++ optional_text "" literal_text hi
  | .PSlice before rest after => enclosure "[" "]" (comma_join (patterns_text tab false before ++
      (match rest with
        | none => []
        | some (none, _) => [".."]
        | some (some x, m) => [mut_text m ++ ident_text tab x ++ " @ .."]) ++ patterns_text tab false after))

def patterns_text (tab : Symtab) (nested : Bool) : List Pat → List String
  | [] => []
  | p :: ps => pattern_text_in tab nested p :: patterns_text tab nested ps

def field_patterns_text (tab : Symtab) : List (SymId × Pat) → List String
  | [] => []
  | (n, p) :: fs => (name_text tab n ++ ": " ++ pattern_text_in tab false p) :: field_patterns_text tab fs

end

def pattern_text (tab : Symtab) (p : Pat) : String := pattern_text_in tab false p

/-! ## Attributes, generics and signatures -/

def derive_text : Derive → String
  | .DClone => "Clone"
  | .DCopy => "Copy"
  | .DPartialEq => "PartialEq"
  | .DEq => "Eq"
  | .DPartialOrd => "PartialOrd"
  | .DOrd => "Ord"
  | .DHash => "Hash"
  | .DDefault => "Default"
  | .DDebug => "Debug"

def lint_text (s : LintSettings) : String :=
  "allow" ++ parens (comma_join (s.paths.map ("::".intercalate ·) ++ match s.reason with
    | none => []
    | some r => ["reason = " ++ quoted_string r]))

def repr_text : ReprHint → String
  | .ReprRust => "Rust"
  | .ReprC => "C"
  | .ReprTransparent => "transparent"
  | .ReprPacked n => s!"packed({n})"
  | .ReprAlign n => s!"align({n})"
  | .ReprInt i => type_text #[] (.TyInt i)

def attr_text : Attr → String
  | .Inline => "#[inline]\n"
  | .TestAttr => "#[test]\n"
  | .CfgTest => "#[cfg(test)]\n"
  | .Repr hints => "#[repr" ++ parens (comma_join (hints.map repr_text)) ++ "]\n"
  | .Derive ds => "#[derive" ++ parens (comma_join (ds.map derive_text)) ++ "]\n"
  | .Allow spec => "#[" ++ lint_text spec ++ "]\n"
  | .Unsafe => ""
  | .NoMangle unsf => if unsf then "#[unsafe(no_mangle)]\n" else "#[no_mangle]\n"

def attrs_text (attrs : List Attr) : String := String.join (attrs.map attr_text)

def bound_text (tab : Symtab) : Bound → String
  | .BTrait p [.TyDynFn args ret] =>
    path_text tab p ++ parens (comma_join (types_text tab args)) ++ " -> " ++ type_text tab ret
  | .BTrait p ts => path_text tab p ++ angles (types_text tab ts)
  | .BLifetime l => lifetime_text tab l
  | .BMaybeSized => "?Sized"

def bounds_text (tab : Symtab) (bs : List Bound) : String := " + ".intercalate (bs.map (bound_text tab))

def gparam_text (tab : Symtab) : Gparam → String
  | .GPType n bs => name_text tab n ++ if bs.isEmpty then "" else ": " ++ bounds_text tab bs
  | .GPLifetime l => lifetime_text tab l
  | .GPConst n => "const " ++ name_text tab n ++ ": usize"

def predicate_text (tab : Symtab) : Wpred → String
  | .WType t bs => type_text tab t ++ ": " ++ bounds_text tab bs
  | .WLifetime l ls => lifetime_text tab l ++ ": " ++ " + ".intercalate (ls.map (lifetime_text tab))

def where_text (tab : Symtab) (ws : List Wpred) : String :=
  if ws.isEmpty then "" else " where " ++ comma_join (ws.map (predicate_text tab))

def unsafe_text (attrs : List Attr) : String := if attrs.contains .Unsafe then "unsafe " else ""

def signature_text (tab : Symtab) (s : FnSig) : String :=
  if s.is_value then "const " ++ name_text tab s.name ++ optional_text ": " (type_text tab) s.ret else
  (if s.is_const then "const " else "") ++ fn_words ⟨s.is_unsafe, s.abi⟩ ++ " " ++ name_text tab s.name ++ angles (s.gparams.map (gparam_text tab)) ++
    parens (comma_join (s.args.map fun (p, t) => pattern_text_in tab true p ++ ": " ++ type_text tab t)) ++
    optional_text " -> " (type_text tab) s.ret ++ where_text tab s.preds

/-! ## Macros -/

mutual

def token_text : Lexeme → String
  | .Atom _ s => s ++ " "
  | .Group .Round ts => "( " ++ tokens_text ts ++ ") "
  | .Group .Square ts => "[ " ++ tokens_text ts ++ "] "
  | .Group .Curly ts => "{ " ++ tokens_text ts ++ "} "

def tokens_text : List Lexeme → String
  | [] => ""
  | t :: ts => token_text t ++ tokens_text ts

end

def macro_text : MacroItem → String
  | .MacroRules n lhs rhs => "macro_rules! " ++ n ++ " { " ++ token_text (.Group .Round lhs) ++ "=> " ++
      token_text (.Group .Curly rhs) ++ "}"
  | .MacroInvocation n args => n ++ "!" ++ token_text (.Group .Round args) ++ ";"

/-! ## Expressions -/

def member_text (tab : Symtab) : Member → String
  | .NamedField n => name_text tab n
  | .TupleIdx n => toString n

def unary_text : Uop → String
  | .OpNeg => "-"
  | .OpNot => "!"
  | .OpDeref => "*"

def parenthesize (context_prec prec : Nat) (s : String) : String :=
  if context_prec > prec then parens s else s

def else_text (alt : Option Expr) : List String → String
  | [] => ""
  | s :: _ => " else " ++ match alt with
    | some (.mk (.EIf _ _ _) _) | some (.mk (.EIfLet _ _ _ _) _) | some (.mk (.EIfLetChain _ _ _) _)
    | some (.mk (.EBlock _) _) => s
    | _ => braces s

def if_clause_text (tab : Symtab) (p : Option Pat) (s : String) : String :=
  (match p with
    | none => ""
    | some p => "let " ++ pattern_text tab p ++ " = ") ++ parens s

/-- After a cast, a `<` would begin generic arguments. -/
def ends_in_cast : Expr → Bool
  | .mk (.ECast _ _) _ => true
  | .mk (.EBinOp _ _ r) _ => ends_in_cast r
  | _ => false

/-- An element of a list as text, of an option as a list of at most one. -/
def some_text (pre : String) : List String → String
  | [] => ""
  | s :: _ => pre ++ s

/-! ## Items without the expressions in them -/

def fields_text (tab : Symtab) : Fields → String
  | .FUnit => ""
  | .FTuple fs => parens (comma_join (fs.map fun (v, t) => vis_text v ++ type_text tab t))
  | .FNamed fs => " " ++ braces (comma_join (fs.map fun (v, n, t) =>
      vis_text v ++ name_text tab n ++ ": " ++ type_text tab t))

mutual

def use_text (tab : Symtab) : UseTree → String
  | .UName n => name_text tab n
  | .URename n r => name_text tab n ++ " as " ++ name_text tab r
  | .UGlob => "*"
  | .UPath n next => name_text tab n ++ "::" ++ use_text tab next
  | .UGroup xs => braces (comma_join (uses_text tab xs))

def uses_text (tab : Symtab) : List UseTree → List String
  | [] => []
  | x :: xs => use_text tab x :: uses_text tab xs

end

/-- An enum with the discriminants that are written. -/
def enum_text (tab : Symtab) (values : List (SymId × String)) : Item → String
  | .IEnum attrs v n gs ws variants => attrs_text attrs ++ vis_text v ++ "enum " ++ name_text tab n ++
      angles (gs.map (gparam_text tab)) ++ where_text tab ws ++ " " ++
      braces (comma_join (variants.map fun (n, fs) => name_text tab n ++ fields_text tab fs ++
        some_text " = " (values.lookup n).toList))
  | _ => ""

/-! ## Expressions, blocks and items -/

mutual

def expression_text (tab : Symtab) (context_prec : Nat) : Expr → String
  | .mk k _ => expression_kind_text tab context_prec k
termination_by structural e => e

def expressions_text (tab : Symtab) : List Expr → List String
  | [] => []
  | e :: es => expression_text tab 0 e :: expressions_text tab es
termination_by structural es => es

def field_expression_text (tab : Symtab) : SymId × Expr → String
  | (n, e) => (if n == BASE_FIELD then ".." else name_text tab n ++ ": ") ++ expression_text tab 0 e
termination_by structural x => x

def field_expressions_text (tab : Symtab) : List (SymId × Expr) → List String
  | [] => []
  | x :: xs => field_expression_text tab x :: field_expressions_text tab xs
termination_by structural xs => xs

def clause_text (tab : Symtab) : Option Pat × Expr → String
  | (p, e) => if_clause_text tab p (expression_text tab 0 e)
termination_by structural x => x

def clauses_text (tab : Symtab) : List (Option Pat × Expr) → List String
  | [] => []
  | x :: xs => clause_text tab x :: clauses_text tab xs
termination_by structural xs => xs

def opt_expression_text (tab : Symtab) : Option Expr → List String
  | none => []
  | some e => [expression_text tab 0 e]
termination_by structural x => x

/-- An end of a range. -/
def bound_expression_text (tab : Symtab) : Option Expr → List String
  | none => []
  | some e => [expression_text tab (range_precedence + 1) e]
termination_by structural x => x

def expression_kind_text (tab : Symtab) (context_prec : Nat) : EKind → String
  | .ELit l => literal_text l
  | .EVar x => ident_text tab x
  | .EPath p ts => path_text tab p.written_path ++ turbofish tab ts
  | .EAssocPath p ts n => assoc_path_text tab p ts n
  | .ETuple es => tuple_text (expressions_text tab es)
  | .EArray es => enclosure "[" "]" (comma_join (expressions_text tab es))
  | .ECtor p ts es => path_text tab p.written_path ++ turbofish tab ts ++
      if es.isEmpty then "" else parens (comma_join (expressions_text tab es))
  | .EStruct p ts fs => parenthesize context_prec 0 (path_text tab p.written_path ++ turbofish tab ts ++
      " " ++ braces (comma_join (field_expressions_text tab fs)))
  | .EField e f => parenthesize context_prec postfix_precedence
      (expression_text tab postfix_precedence e ++ "." ++ member_text tab f)
  | .EIndex a i => parenthesize context_prec postfix_precedence
      (expression_text tab postfix_precedence a ++ enclosure "[" "]" (expression_text tab 0 i))
  | .EUnOp op e => parenthesize context_prec unary_precedence
      (unary_text op ++ expression_text tab unary_precedence e)
  | .EBinOp op l r =>
    let (token, p) := write_operator op
    let protect_cast := (op == .OpLt || op == .OpShl) && ends_in_cast l
    let lhs := expression_text tab
      (if protect_cast then cast_precedence + 1 else if p == 4 then p + 1 else p) l
    parenthesize context_prec p (lhs ++ " " ++ token ++ " " ++ expression_text tab (p + 1) r)
  | .ECast e t => parenthesize context_prec cast_precedence
      (expression_text tab cast_precedence e ++ " as " ++ type_text tab t)
  | .EBorrow m e => parenthesize context_prec unary_precedence
      ("&" ++ mut_text m ++ expression_text tab (unary_precedence + 1) e)
  | .ECall e ts args => parenthesize context_prec postfix_precedence
      ((match e with
          | .mk (.EField _ (.NamedField _)) _ | .mk (.ETraitPath _ _ _ _) _ => parens (expression_text tab 0 e)
          | _ => expression_text tab postfix_precedence e) ++ turbofish tab ts ++
        parens (comma_join (expressions_text tab args)))
  | .EMethod e s ts args _ => parenthesize context_prec postfix_precedence
      (expression_text tab postfix_precedence e ++ "." ++ name_text tab s ++ turbofish tab ts ++
        parens (comma_join (expressions_text tab args)))
  | .ETraitCall tr t s ts args => parenthesize context_prec postfix_precedence
      (enclosure "<" ">" (type_text tab t ++ " as " ++ path_text tab tr) ++ "::" ++ name_text tab s ++
        turbofish tab ts ++ parens (comma_join (expressions_text tab args)))
  | .ETraitPath tr t s ts => enclosure "<" ">" (type_text tab t ++ " as " ++ path_text tab tr) ++ "::" ++
      name_text tab s ++ turbofish tab ts
  | .ETry e => parenthesize context_prec postfix_precedence (expression_text tab postfix_precedence e ++ "?")
  | .EIdentity p ts e => parenthesize context_prec postfix_precedence
      (path_text tab p ++ turbofish tab ts ++ parens (expression_text tab 0 e))
  | .EBoxNew p e => (match p with
      | none => "::std::boxed::Box::new"
      | some p => path_text tab p) ++ parens (expression_text tab 0 e)
  | .ERcNew p e => (match p with
      | none => "::std::rc::Rc::new"
      | some p => path_text tab p) ++ parens (expression_text tab 0 e)
  | .EPanic msg => "panic!" ++ parens (optional_text "" (fun m => text_of_bytes m.spelling) msg)
  | .EClosure moved args ret body => parenthesize context_prec 0
      ((if moved then "move " else "") ++ "|" ++ comma_join (args.map fun (p, t) =>
          pattern_text_in tab true p ++ optional_text ": " (type_text tab) t) ++ "|" ++
        optional_text " -> " (type_text tab) ret ++ " " ++ expression_text tab 0 body)
  | .EBlock b => parenthesize context_prec 0 (block_text tab b)
  | .EIf c yes alt => parenthesize context_prec 0
      ("if " ++ parens (expression_text tab 0 c) ++ " " ++ block_text tab yes ++
        else_text alt (opt_expression_text tab alt))
  | .EIfLet p e yes alt => parenthesize context_prec 0
      ("if let " ++ pattern_text tab p ++ " = " ++ parens (expression_text tab 0 e) ++ " " ++
        block_text tab yes ++ else_text alt (opt_expression_text tab alt))
  | .EIfLetChain cs yes alt => parenthesize context_prec 0
      ("if " ++ " && ".intercalate (clauses_text tab cs) ++ " " ++ block_text tab yes ++
        else_text alt (opt_expression_text tab alt))
  | .EMatch e arms => parenthesize context_prec 0
      ("match " ++ parens (expression_text tab 0 e) ++ " " ++ braces (comma_join (arms_text tab arms)))
  | .ELoop b => parenthesize context_prec 0 ("loop " ++ block_text tab b)
  | .EWhile c b => parenthesize context_prec 0
      ("while " ++ parens (expression_text tab 0 c) ++ " " ++ block_text tab b)
  | .EAssign l r => parenthesize context_prec 1
      (expression_text tab 2 l ++ " = " ++ expression_text tab 1 r)
  | .EAssignOp op l r => parenthesize context_prec 1
      (expression_text tab 2 l ++ " " ++ (write_operator op).1 ++ "= " ++ expression_text tab 1 r)
  | .EAddrOf m e => parenthesize context_prec unary_precedence
      ((if m == .Mut then "&raw mut " else "&raw const ") ++ expression_text tab (unary_precedence + 1) e)
  | .EUnsafe b => parenthesize context_prec 0 ("unsafe " ++ block_text tab b)
  | .EConst b => parenthesize context_prec 0 ("const " ++ block_text tab b)
  | .ERange lo hi kind => parenthesize context_prec range_precedence
      (some_text "" (bound_expression_text tab lo) ++ (match kind with
        | .HalfOpen => ".."
        | .Closed => "..=") ++ some_text "" (bound_expression_text tab hi))
  | .ERepeat e n => enclosure "[" "]" (expression_text tab 0 e ++ "; " ++ toString n)
  | .ERepeatOf e n => enclosure "[" "]" (expression_text tab 0 e ++ "; " ++ type_text tab n)
  | .EBuiltin f ts args => ((toString (repr f)).splitOn ".").getLastD "" ++ "#" ++ turbofish tab ts ++
      parens (comma_join (expressions_text tab args))
  | .EBreak l e => parenthesize context_prec 0
      ("break" ++ optional_text " '" (name_text tab) l ++ some_text " " (opt_expression_text tab e))
  | .EContinue l => "continue" ++ optional_text " '" (name_text tab) l
  | .EOffsetOf t fs => "::std::mem::offset_of!" ++ parens (type_text tab t ++ ", " ++ ".".intercalate (fs.map (member_text tab)))
  | .EReturn e => parenthesize context_prec 0 ("return" ++ some_text " " (opt_expression_text tab e))
  | .ELabeled l e => parenthesize context_prec 0 ("'" ++ name_text tab l ++ ": " ++ expression_text tab 0 e)
  | .EFor p e b => parenthesize context_prec 0
      ("for " ++ pattern_text tab p ++ " in " ++ parens (expression_text tab 0 e) ++ " " ++ block_text tab b)
termination_by structural k => k

def arm_text (tab : Symtab) : Arm → String
  | .mk p g body => pattern_text tab p ++ some_text " if " (opt_expression_text tab g) ++ " => " ++
      expression_text tab 0 body
termination_by structural a => a

def arms_text (tab : Symtab) : List Arm → List String
  | [] => []
  | a :: arms => arm_text tab a :: arms_text tab arms
termination_by structural arms => arms

def block_text (tab : Symtab) : Blk → String
  | .mk ss tail => braces (" ".intercalate (statements_text tab ss ++ opt_expression_text tab tail))
termination_by structural b => b

/-- The value of an associated constant. -/
def value_text (tab : Symtab) : Blk → String
  | .mk _ e => some_text " = " (opt_expression_text tab e) ++ ";"
termination_by structural b => b

def statement_text (tab : Symtab) : Stmt → String
  | .SLet p t init => "let " ++ pattern_text_in tab true p ++ optional_text ": " (type_text tab) t ++
      some_text " = " (opt_expression_text tab init) ++ ";"
  | .SExpr e semi => expression_text tab 0 e ++ if semi then ";" else ""
  | .SReturn e => "return" ++ some_text " " (opt_expression_text tab e) ++ ";"
  | .SBreak => "break;"
  | .SContinue => "continue;"
  | .SLocalFn f => function_text tab f
  | .SLetElse p t init els => "let " ++ pattern_text_in tab true p ++ optional_text ": " (type_text tab) t ++
      " = " ++ parens (expression_text tab 0 init) ++ " else " ++ block_text tab els ++ ";"
  | .SLocalItem i => item_text tab i
termination_by structural s => s

def statements_text (tab : Symtab) : List Stmt → List String
  | [] => []
  | s :: ss => statement_text tab s :: statements_text tab ss
termination_by structural ss => ss

def function_text (tab : Symtab) : FnDecl → String
  | .mk attrs v sig b => attrs_text attrs ++ vis_text v ++ signature_text tab sig ++
      if sig.is_value then value_text tab b else " " ++ block_text tab b
termination_by structural d => d

def item_text (tab : Symtab) : Item → String
  | .IFn f => function_text tab f
  | .IStruct attrs v n gs ws fields => attrs_text attrs ++ vis_text v ++ "struct " ++ name_text tab n ++
      angles (gs.map (gparam_text tab)) ++ (match fields with
        | .FNamed _ => where_text tab ws ++ fields_text tab fields
        | _ => fields_text tab fields ++ where_text tab ws ++ ";")
  | .IUnion attrs v n gs ws fields => attrs_text attrs ++ vis_text v ++ "union " ++ name_text tab n ++
      angles (gs.map (gparam_text tab)) ++ where_text tab ws ++ fields_text tab fields
  | .IEnum attrs v n gs ws variants => enum_text tab [] (.IEnum attrs v n gs ws variants)
  | .IDiscriminants values i => enum_text tab (values_text tab values) i
  | .ITrait attrs v tr gs bounds ws sigs defaults => attrs_text attrs ++ vis_text v ++ unsafe_text attrs ++
      "trait " ++ path_text tab tr ++
      angles (gs.map (gparam_text tab)) ++ (if bounds.isEmpty then "" else ": " ++ bounds_text tab bounds) ++
      where_text tab ws ++ " " ++ braces (" ".intercalate (sigs.map fun s =>
        ((functions_text tab defaults).lookup s.name).getD (signature_text tab s ++ ";")))
  | .IImpl attrs gs tr t ws fns =>
      let (types, ws) := split_assoc_types ws
      attrs_text attrs ++ unsafe_text attrs ++ "impl" ++ angles (gs.map (gparam_text tab)) ++ " " ++
      (match tr with
        | none => ""
        | some p => path_text tab p ++ " for ") ++ type_text tab t ++ where_text tab ws ++ " " ++
      braces ("\n".intercalate (types.map (fun (n, t) => "type " ++ name_text tab n ++ " = " ++ type_text tab t ++ ";") ++
        (functions_text tab fns).map (·.2)))
  | .IAlias v n gs ws t => vis_text v ++ "type " ++ name_text tab n ++ angles (gs.map (gparam_text tab)) ++
      where_text tab ws ++ " = " ++ type_text tab t ++ ";"
  | .IConst v n t e => vis_text v ++ "const " ++ name_text tab n ++ ": " ++ type_text tab t ++ " = " ++
      expression_text tab 0 e ++ ";"
  | .IStatic attrs v m n t e => attrs_text attrs ++ vis_text v ++ "static " ++ mut_text m ++ name_text tab n ++
      ": " ++ type_text tab t ++ " = " ++ expression_text tab 0 e ++ ";"
  | .IUse v tree => vis_text v ++ "use " ++ use_text tab tree ++ ";"
  | .IMacro m => macro_text m
  | .IMod v n none => vis_text v ++ "mod " ++ name_text tab n ++ ";"
  | .IMod v n (some xs) => vis_text v ++ "mod " ++ name_text tab n ++ " " ++
      braces ("\n".intercalate (items_text tab xs))
  | .IAttributed attrs i => attrs_text attrs ++ item_text tab i
  | .IModuleLints lints xs =>
    "\n\n".intercalate (lints.map (fun spec => "#![" ++ lint_text spec ++ "]") ++ items_text tab xs)
termination_by structural i => i

def items_text (tab : Symtab) : List Item → List String
  | [] => []
  | i :: is => item_text tab i :: items_text tab is
termination_by structural is => is

def values_text (tab : Symtab) : List (SymId × Expr) → List (SymId × String)
  | [] => []
  | (n, e) :: xs => (n, expression_text tab 0 e) :: values_text tab xs
termination_by structural xs => xs

def functions_text (tab : Symtab) : List FnDecl → List (SymId × String)
  | [] => []
  | .mk attrs v sig b :: fs =>
    (sig.name, function_text tab (.mk attrs v sig b)) :: functions_text tab fs
termination_by structural fs => fs

end

def print_module (tab : Symtab) (m : Module) : Bytes :=
  source_bytes ("\n\n".intercalate (items_text tab m.items) ++ "\n")

def print_crate (c : Crate) : List (PathId × Bytes) :=
  c.modules.map fun m => (m.path, print_module c.symtab m)

end RustLight
