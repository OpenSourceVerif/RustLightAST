theory Frontend_Test
  imports Rust_Import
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

lemma type_name_classification:
  "named_type ''Self'' [] [] = TySelf \<and> named_type ''BigInt'' [] [] = TyBigInt \<and>
   named_type ''u32'' [] [] = TyInt U32 \<and> named_type ''Box'' [1] [] = TyAdt [1] [] \<and>
   named_type ''PhantomData'' [] [TyBool] = TyPhantom TyBool \<and>
   qualified_type [[],''std'',''boxed'',''Box''] [] [TyBool] = TyBox TyBool \<and>
   qualified_type [''std'',''rc'',''Rc''] [] [TyBool] = TyRc TyBool \<and>
   qualified_type [''other'',''rc'',''Rc''] [1] [TyBool] = TyAdt [1] [TyBool]"
  by eval

lemma inner_lint_prefix:
  "let attr = (\<lambda>s. [ty_sym ''#'', ty_sym ''!'', Group Square [Atom NameTok s, Group Round []]]);
       outer = [ty_sym ''#'', Group Square [Atom NameTok ''derive'', Group Round []]];
       ordinary = [Atom NameTok ''fn'']
   in strip_inner_lints (attr ''allow'' @ attr ''allow'' @ ordinary) = ordinary \<and>
      strip_inner_lints (attr ''allow'' @ attr ''warn'' @ ordinary) = attr ''warn'' @ ordinary \<and>
      strip_inner_lints outer = outer \<and> strip_inner_lints [ty_sym ''#''] = [ty_sym ''#'']"
  by eval

lemma decoded_literals:
  "stable (''fn f() -> char { '' @ [CHR 0x27, CHR 0x5C] @ ''u{1f980}'' @ [CHR 0x27] @ '' }'') \<and>
   read_lit (Atom LiteralTok (''br#'' @ [CHR 0x22] @ ''hello'' @ [CHR 0x22] @ ''#'')) =
     Some (LByteStr (source_bytes ''hello'')) \<and>
   read_lit (Atom LiteralTok ''0xff_u32'') = Some (LInt 255 (Some U32))"
  by eval

lemma owned_primitives:
  "(case parse_module initial_symtab (source_bytes
       ''fn box_it(x: u32) -> Box<u32> { Box::new(x) } fn rc_it(x: u32) -> Rc<u32> { Rc::new(x) } fn abort() -> ! { panic!() }'') of
     Some (_, Module []
       [IFn (FnDecl _ _ _ (Body [] (Some (Expr (EBoxNew _) None)))),
        IFn (FnDecl _ _ _ (Body [] (Some (Expr (ERcNew _) None)))),
        IFn (FnDecl _ _ _ (Body [] (Some (Expr (EPanic None) None))))]) \<Rightarrow> True
    | _ \<Rightarrow> False)"
  by eval

lemma rejects_invalid_syntax:
  "parse_module initial_symtab (source_bytes ''fn bad(x: u32) -> u32 { x + }'') = None \<and>
   parse_module initial_symtab (source_bytes ''fn bad( {}'') = None"
  by eval

lemma sugar_and_scopes_roundtrip:
  "stable ''fn f(mut x: u32) -> u32 { while x < 10 { x += 1; } if let Some(y) = Some(x) { y } else { 0 } }''"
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

rust_import imported_crate = "fixtures/import_crate"

lemma imported_modules_have_shared_symbols:
  "(case imported_crate of Crate tab [Module [] _, Module [p] _] \<Rightarrow>
    spelling tab p = Some (source_bytes ''ops'') | _ \<Rightarrow> False)"
  by eval

end
