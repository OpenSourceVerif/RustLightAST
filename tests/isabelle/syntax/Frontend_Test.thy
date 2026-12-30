theory Frontend_Test
  imports "RustLight_Syntax.Rust_Import"
begin

definition reprint :: "byte list \<Rightarrow> byte list option" where
  "reprint input = map_option (\<lambda>(tab, m). print_module tab m) (parse_module initial_symtab input)"

definition stable :: "string \<Rightarrow> bool" where
  "stable text = (case reprint (source_bytes text) of
     None \<Rightarrow> False | Some output \<Rightarrow> reprint output = Some output)"

lemma canonical_precedence:
  "reprint (source_bytes ''pub fn f(x: u32) -> u32 { (x+1)*(x-2) }'') =
    Some (source_bytes (''pub fn f(x: u32) -> u32 { (x + 1) * (x - 2) }'' @ newline))"
  by eval

definition roundtrips_as :: "string \<Rightarrow> string \<Rightarrow> bool" where
  "roundtrips_as src printed = (case parse_module initial_symtab (source_bytes src) of
     None \<Rightarrow> False | Some (tab, m) \<Rightarrow> (let out = print_module tab m in
       out = source_bytes (printed @ newline) \<and> map_option snd (parse_module tab out) = Some m))"

lemma nested_reference_types:
  "roundtrips_as ''fn f(x: & &u32, y: & &mut u32) {}''
                 ''fn f(x: &&u32, y: &&mut u32) {}'' \<and>
   roundtrips_as ''fn f(x: & & &u8, a: bool, b: bool) -> bool { a && b }''
                 ''fn f(x: &&&u8, a: bool, b: bool) -> bool { a && b }''"
  by eval

lemma constructor_pattern_roundtrip:
  "roundtrips_as ''fn f(x: E) { match x { E::Ready => (), E::Empty() => (), E::Value(v) => (), Ready => (), Empty() => () } }''
                 ''fn f(x: E) { match (x) { E::Ready => (), E::Empty() => (), E::Value(v) => (), Ready => (), Empty() => () } }''"
  by eval

lemma nested_or_patterns:
  "roundtrips_as ''fn f(x: u8) { match x { (0 | 1) | (2 | 3) => (), _ => () } }''
                 ''fn f(x: u8) { match (x) { (0 | 1) | (2 | 3) => (), _ => () } }''"
  by eval

lemma closure_or_pattern_roundtrip:
  "roundtrips_as ''fn f() { let g = |(true | false): bool| 0u8; }''
                 ''fn f() { let g = |(true | false): bool| 0u8; }'' \<and>
   roundtrips_as ''fn f() { let g = move |(true | false), x| x; }''
                 ''fn f() { let g = move |(true | false), x| x; }''"
  by eval

lemma parameter_and_let_or_pattern_roundtrip:
  "roundtrips_as ''fn f((true | false): bool) {}''
                 ''fn f((true | false): bool) {}'' \<and>
   roundtrips_as ''fn f(x: bool) { let (true | false) = x; }''
                 ''fn f(x: bool) { let (true | false) = x; }''"
  by eval

lemma else_if_let_roundtrip:
  "roundtrips_as ''fn f(x: Option<u8>) -> u8 { if false { 0 } else if let Some(v) = x { v } else { 1 } }''
                 ''fn f(x: Option<u8>) -> u8 { if (false) { 0 } else if let Some(v) = (x) { v } else { 1 } }'' \<and>
   roundtrips_as ''fn f(a: bool, b: bool) { if a {} else if b {} }''
                 ''fn f(a: bool, b: bool) { if (a) {} else if (b) {} }''"
  by eval

lemma cast_before_angle_operator:
  "roundtrips_as ''fn f(x: u8, y: u32) -> bool { (x as u32) < y }''
                 ''fn f(x: u8, y: u32) -> bool { (x as u32) < y }'' \<and>
   roundtrips_as ''fn f(x: u8) -> u32 { (x as u32) << 1 }''
                 ''fn f(x: u8) -> u32 { (x as u32) << 1 }'' \<and>
   roundtrips_as ''fn f(x: u8, y: u32) -> bool { (1 + x as u32) < y }''
                 ''fn f(x: u8, y: u32) -> bool { (1 + x as u32) < y }''"
  by eval

lemma block_expression_boundaries:
  "roundtrips_as ''struct S { x: u8 } fn f() -> u8 { if true {} S { x: 1 }.x }''
    (''struct S { x: u8 }'' @ newline @ newline @ ''fn f() -> u8 { if (true) {} (S { x: 1 }).x }'') \<and>
   roundtrips_as ''fn g(x: u8) -> bool { if true {} 1 + (x as u8) < x }''
                 ''fn g(x: u8) -> bool { if (true) {} (1 + x as u8) < x }'' \<and>
   roundtrips_as ''fn f(b: bool) -> u8 { (if b { g } else { h })(1) }''
                 ''fn f(b: bool) -> u8 { (if (b) { g } else { h })(1) }'' \<and>
   roundtrips_as ''fn f(x: u8) -> u8 { { x }.wrapping_add(1) }''
                 ''fn f(x: u8) -> u8 { ({ x }).wrapping_add(1) }'' \<and>
   roundtrips_as ''fn f(x: bool) { match x { true => {} (false) => {} } }''
                 ''fn f(x: bool) { match (x) { true => {}, false => {} } }''"
  by eval

lemma type_name_classification:
  "named_type ''Self'' [] [] = TySelf \<and> named_type ''BigInt'' [] [] = TyBigInt \<and>
   named_type ''u32'' [] [] = TyInt U32 \<and> named_type ''Box'' [1] [] = TyAdt (source_path [1]) [] \<and>
   named_type ''PhantomData'' [] [TyBool] = TyContainer [] CPhantom TyBool \<and>
   qualified_type [[],''std'',''boxed'',''Box''] [] [TyBool] = TyContainer [] CBox TyBool \<and>
   qualified_type [''std'',''rc'',''Rc''] [] [TyBool] = TyContainer [] CRc TyBool \<and>
   qualified_type [''std'',''marker'',''PhantomData''] [] [TyBool] = TyContainer [] CPhantom TyBool \<and>
   qualified_type [''other'',''marker'',''PhantomData''] [1] [TyBool] = TyAdt (source_path [1]) [TyBool] \<and>
   qualified_type [''other'',''rc'',''Rc''] [1] [TyBool] = TyAdt (source_path [1]) [TyBool]"
  by eval

lemma phantom_data_roundtrip:
  "roundtrips_as ''use std::marker::PhantomData; fn f(_: PhantomData<u8>) {}''
    (''use std::marker::PhantomData;'' @ newline @ newline @
     ''fn f(_: PhantomData<u8>) {}'')"
  by eval

lemma container_type_paths_roundtrip:
  "roundtrips_as ''pub struct Box<T>(T); pub fn f(x: Box<u8>) -> u8 { x.0 }''
    (''pub struct Box<T>(T);'' @ newline @ newline @ ''pub fn f(x: Box<u8>) -> u8 { x.0 }'') \<and>
   roundtrips_as ''fn f(x: ::std::boxed::Box<u8>, y: std::rc::Rc<bool>) {}''
                 ''fn f(x: ::std::boxed::Box<u8>, y: std::rc::Rc<bool>) {}''"
  by eval

lemma allow_roundtrip:
  "roundtrips_as ''#[allow(overflowing_literals)] fn f() -> u8 { 256 }''
    (''#[allow(overflowing_literals)]'' @ newline @ ''fn f() -> u8 { 256 }'') \<and>
   roundtrips_as ''mod x { #![allow(overflowing_literals)] const C: u8 = 256; }''
    (''mod x { #![allow(overflowing_literals)]'' @ newline @ newline @ ''const C: u8 = 256; }'') \<and>
   roundtrips_as ''#![allow(overflowing_literals)] const C: u8 = 256;''
    (''#![allow(overflowing_literals)]'' @ newline @ newline @ ''const C: u8 = 256;'') \<and>
   (let attr = ''#[allow(dead_code, clippy::identity_op, reason = '' @
       [CHR 0x22] @ ''fixture'' @ [CHR 0x22] @ '')]''
    in roundtrips_as (attr @ '' const C: u8 = 1;'') (attr @ newline @ ''const C: u8 = 1;''))"
  by eval

lemma decoded_literals:
  "stable (''fn f() -> char { '' @ [CHR 0x27, CHR 0x5C] @ ''u{1f980}'' @ [CHR 0x27] @ '' }'') \<and>
   read_lit (Atom LiteralTok (''br#'' @ [CHR 0x22] @ ''hello'' @ [CHR 0x22] @ ''#'')) =
     Some (LByteStr (source_bytes ''hello'')) \<and>
   read_lit (Atom LiteralTok ''0xff_u32'') = Some (LInt 255 (Some U32))"
  by eval

lemma literal_line_endings_roundtrip:
  "let quote = [CHR 0x22]; prefix = ''fn f() { ''; end = quote @ '' }'';
       printed = prefix @ quote @ ''a'' @ [CHR 0x5C] @ ''nb'' @ end
   in roundtrips_as (prefix @ ''r'' @ quote @ ''a'' @ [CHR 0x0D, CHR 0x0A] @ ''b'' @ end) printed \<and>
      roundtrips_as (prefix @ quote @ ''a'' @ [CHR 0x0D, CHR 0x0A] @ ''b'' @ end) printed \<and>
      (let escaped = prefix @ quote @ ''a'' @ [CHR 0x5C] @ ''r'' @ [CHR 0x5C] @ ''nb'' @ end
       in roundtrips_as escaped escaped)"
  by eval

lemma literal_continuation_roundtrip:
  "let quote = [CHR 0x22]; slash = [CHR 0x5C]; prefix = ''fn f() { ''; end = quote @ '' }'';
       source = quote @ ''a'' @ slash @ [CHR 0x0A, CHR 0x09, CHR 0x0B, CHR 0x0C] @ '' b'' @ end;
       printed = quote @ ''a'' @ slash @ ''x0b'' @ slash @ ''x0c b'' @ end
   in roundtrips_as (prefix @ source) (prefix @ printed) \<and>
      roundtrips_as (prefix @ ''b'' @ source) (prefix @ ''b'' @ printed)"
  by eval

lemma owned_primitives:
  "(case parse_module initial_symtab (source_bytes
       ''fn box_it(x: u32) -> Box<u32> { Box::new(x) } fn rc_it(x: u32) -> Rc<u32> { Rc::new(x) } fn abort() -> ! { panic!() }'') of
     Some (_, Module []
       [IFn (FnDecl _ _ _ (Body [] (Some (Expr (EBoxNew (Some _) _) None)))),
        IFn (FnDecl _ _ _ (Body [] (Some (Expr (ERcNew (Some _) _) None)))),
        IFn (FnDecl _ _ _ (Body [] (Some (Expr (EPanic None) None))))]) \<Rightarrow> True
    | _ \<Rightarrow> False)"
  by eval

lemma macro_string_token_roundtrip:
  "let quote = [CHR 0x22];
       raw = ''r#'' @ quote @ ''hello'' @ quote @ ''#'';
       cooked = quote @ [CHR 0x5C] @ ''x68ello'' @ quote;
       call = (\<lambda>msg. ''fn f() { panic!('' @ msg @ ''); }'')
    in roundtrips_as (call raw) (call raw) \<and>
       roundtrips_as (call cooked) (call cooked) \<and>
       parse_panic [Atom LiteralTok raw] =
         Some (EPanic (Some (MacroStringLiteral (source_bytes raw) (source_bytes ''hello'')))) \<and>
       parse_panic [Atom LiteralTok cooked] =
         Some (EPanic (Some (MacroStringLiteral (source_bytes cooked) (source_bytes ''hello''))))"
  by eval

lemma rejects_invalid_syntax:
  "parse_module initial_symtab (source_bytes ''fn bad(x: u32) -> u32 { x + }'') = None \<and>
   parse_module initial_symtab (source_bytes ''fn bad( {}'') = None"
  by eval

lemma allocation_call_spellings:
  "roundtrips_as ''struct Box; impl Box { fn new(x: u8) -> u8 { x } } fn f(x: u8) -> u8 { Box::new(x) }''
     (''struct Box;'' @ newline @ newline @ ''impl Box { fn new(x: u8) -> u8 { x } }'' @
      newline @ newline @ ''fn f(x: u8) -> u8 { Box::new(x) }'') \<and>
   roundtrips_as ''fn f(x: u8) { ::std::boxed::Box::new(x); std::rc::Rc::new(x); }''
                 ''fn f(x: u8) { ::std::boxed::Box::new(x); std::rc::Rc::new(x); }''"
  by eval

lemma while_guard_roundtrip:
  "roundtrips_as ''fn f(c: bool) { while c {} }''
                 ''fn f(c: bool) { while (c) {} }'' \<and>
   roundtrips_as ''fn f(mut x: u32) -> u32 { while x < 3 { x += 1; } x }''
                 ''fn f(mut x: u32) -> u32 { while (x < 3) { x += 1; } x }'' \<and>
   roundtrips_as ''fn f(mut c: bool) { while c { c = false } }''
                 ''fn f(mut c: bool) { while (c) { c = false } }''"
  by eval

lemma if_let_condition_roundtrip:
  "roundtrips_as ''fn f() -> u8 { if let Some(x) = Some(1u8) && x == 1 { x } else { 0 } }''
     ''fn f() -> u8 { if let Some(x) = (Some(1u8)) && (x == 1) { x } else { 0 } }'' \<and>
   roundtrips_as ''fn f(c: bool) { if c && let Some(x) = Some(1) && let Some(y) = Some(x) { y; } }''
     ''fn f(c: bool) { if (c) && let Some(x) = (Some(1)) && let Some(y) = (Some(x)) { y; } }'' \<and>
   roundtrips_as ''fn f(a: bool, b: bool) { if let false = (a && b) {} }''
     ''fn f(a: bool, b: bool) { if let false = (a && b) {} }'' \<and>
   roundtrips_as ''fn f(a: bool, b: bool) { if a && b {} }''
     ''fn f(a: bool, b: bool) { if (a && b) {} }''"
  by eval

lemma compound_assignment_roundtrip:
  "roundtrips_as ''fn f(mut x: (u32,)) -> u32 { x.0 += 1; x.0 <<= 2u8; x.0 }''
                 ''fn f(mut x: (u32,)) -> u32 { x.0 += 1; x.0 <<= 2u8; x.0 }''"
  by eval

lemma parenthesized_public_tuple_field_roundtrip:
  "roundtrips_as ''pub struct Wrapped(pub (u8), pub(crate) (bool), pub (u16,));''
                 ''pub struct Wrapped(pub u8, pub(crate) bool, pub (u16,));''"
  by eval

lemma decimal_float_and_tuple_indices:
  "parse_module initial_symtab (source_bytes ''pub fn f() -> u8 { (1.02 * 100.0) as u8 }'') = None \<and>
   roundtrips_as ''pub fn f(x: ((u8,),)) -> u8 { x.0.0 }''
                 ''pub fn f(x: ((u8,),)) -> u8 { x.0.0 }''"
  by eval

lemma generic_types_named_like_primitives_roundtrip:
  "list_all (\<lambda>name.
     let decl = ''pub struct '' @ name @ ''<T>(pub T);'';
         fn_copy = ''pub fn f(x: '' @ name @ ''<u16>) -> '' @ name @ ''<u16> { x }''
     in roundtrips_as (decl @ newline @ fn_copy) (decl @ newline @ newline @ fn_copy))
   [''bool'', ''str'', ''u8'', ''BigInt'']"
  by eval

lemma integer_range_pattern_roundtrip:
  "roundtrips_as
      ''pub fn f(x: i8) -> u8 { match x { -128i8 ..= -3i8 => 1, -2 .. 0 => 2, 0.. => 3 } }''
      ''pub fn f(x: i8) -> u8 { match (x) { -128i8..=-3i8 => 1, -2..0 => 2, 0.. => 3 } }'' \<and>
   roundtrips_as
      ''pub fn f(x: i8) -> u8 { match x { ..= -2 => 1, ..1 => 2, _ => 3 } }''
      ''pub fn f(x: i8) -> u8 { match (x) { ..=-2 => 1, ..1 => 2, _ => 3 } }'' \<and>
   (let bounds = ''b'' @ [CHR 0x27, CHR ''a'', CHR 0x27] @ ''..=b'' @ [CHR 0x27, CHR ''z'', CHR 0x27]
     in roundtrips_as
          (''pub fn f(x: u8) -> bool { match x { '' @ bounds @ '' => true, _ => false } }'')
          (''pub fn f(x: u8) -> bool { match (x) { '' @ bounds @ '' => true, _ => false } }''))"
  by eval

lemma sugar_and_scopes_roundtrip:
  "stable ''fn f(mut x: u32) -> u32 { while x < 10 { x += 1; } if let Some(y) = Some(x) { y } else { 0 } }''"
  by eval

lemma generic_enum_qualifiers_roundtrip:
  "stable ''fn f<T>(x: Option<T>) -> Option<u32> { match x { Option::<T>::None => Option::<u32>::None, _ => Option::Some(0u32) } }''"
  by eval

lemma syntax_slots:
  "(case parse_module initial_symtab (source_bytes ''fn id(x: bool) -> bool { x }'') of
    Some (tab, Module [] [IFn (FnDecl [] Priv (FnSig _ [] [(PRawIdent n, TyBool)] (Some TyBool) [])
       (Body [] (Some (Expr (EVar (Raw use)) None))))]) \<Rightarrow>
       n = use \<and> spelling tab n = Some (source_bytes ''x'')
    | _ \<Rightarrow> False)"
  by eval

lemma ignores_resolved_expression_slots:
  "expression_text initial_symtab 0 (Expr (EVar (Local SYM_CLONE 99)) (Some TyBool)) =
   expression_text initial_symtab 0 (Expr (EVar (Raw SYM_CLONE)) None)"
  by eval

rust_import imported_crate = "../../fixtures/import_crate"

lemma imported_modules_have_shared_symbols:
  "(case imported_crate of Crate tab [Module [] _, Module [p] _] \<Rightarrow>
    spelling tab p = Some (source_bytes ''ops'') | _ \<Rightarrow> False)"
  by eval

lemma generated_patterns:
  "stable ''fn f(x: Result<bool, bool>) { match x { Result::<_, bool>::Ok(v) => v, Result::<bool, _>::Err(_) => false } }'' \<and>
   stable ''fn g(x: Mark<bool>) { let Mark::Wrap(PhantomData::<bool>) = x; }'' \<and>
   stable ''fn h(mut x: L) { while let L::Step(t) = x { x = *t; } }''"
  by eval

lemma generated_display:
  "stable (''fn f(x: &str) { let y = x; panic!('' @ [CHR 0x22] @ ''{}'' @ [CHR 0x22] @ '', y) }'')"
  by eval

lemma fixed_sum_result:
  "stable ''fn decode(x: u8) -> L<u8,u8> { L::Left(x) } fn test(x: u8) -> u8 { match decode(x) { L::<_,u8>::Left(a) => a, L::<u8,_>::Right(b) => b } }''"
  by eval

lemma generated_witness_scope:
  "stable ''fn make<T>() -> L<T,bool> { L::Right(true) } fn f<A>() -> bool { match make() { L::<A,_>::Left(_) => true, L::Right(_) => false } }'' \<and>
   stable ''fn f<T>(x: T) { let Mark::Wrap(PhantomData::<T>) = Mark::Wrap(PhantomData::<T>); }'' \<and>
   parse_module initial_symtab (source_bytes ''fn f() { let PhantomData::<u16> = PhantomData; }'') = None \<and>
   parse_module initial_symtab (source_bytes ''fn f(x: L<u8,bool>) { let x = make(); match x { L::<u16,_>::Left(_) => true, _ => false } }'') = None"
  by eval

end
