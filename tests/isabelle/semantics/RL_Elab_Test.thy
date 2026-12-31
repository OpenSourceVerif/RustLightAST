theory RL_Elab_Test
  imports "RustLight_Semantics.RL_Typing" RL_Elab_Fixtures
begin

fun named_entry :: "crate \<Rightarrow> string list \<Rightarrow> path_id option" where
  "named_entry (Crate tab ms) names = ty_map_options (lookup_symbol tab \<circ> source_bytes) names"

definition flag_program :: "crate \<Rightarrow> crate option" where
  "flag_program c = do {
    roots \<leftarrow> ty_map_options (\<lambda>n. named_entry c [''IntegratedTree_Test'', n])
      [''flags_all'', ''ftree_all'', ''ftree_flip'', ''ftree_size''];
    select_entries roots c }"

definition prepare :: "crate \<Rightarrow> crate option" where
  "prepare c = (let ge = build_genv c in Option.bind (resolve_crate ge c) (elaborate_crate ge))"

definition sample_source :: "string \<Rightarrow> crate option" where
  "sample_source s = parse_crate [([],source_bytes s)]"

lemma sequential_shadowing:
  "(case Option.bind (sample_source ''fn f(x: u32) -> u32 { let x = x + 1; x }'') prepare of
     Some (Crate _ [Module [] [IFn (FnDecl _ _ (FnSig _ _ [(PVar _ (Local s p),_)] _ _)
       (Body [SLet (PVar _ (Local t q)) None (Some (Expr (EBinOp OpAdd
         (Expr (EVar (Local u a)) _) (Expr (ELit (LInt lit None)) (Some (TyInt U32)))) (Some (TyInt U32))))]
         (Some (Expr (EVar (Local v b)) (Some (TyInt U32))))))]]) \<Rightarrow>
        lit = 1 \<and> s = t \<and> t = u \<and> u = v \<and> a = p \<and> b = q \<and> index_value p < index_value q
   | _ \<Rightarrow> False)" by eval

lemma identity_mono:
  "Option.bind (sample_source ''fn f(x: u32) -> u32 { std::convert::identity::<u32>(x) }'') prepare \<noteq> None"
  by eval

lemma shadowed_builtins_rejected:
  "Option.bind (sample_source
     ''mod std { pub mod convert { pub fn identity(x: u8) -> u8 { x + 1 } } } fn f() -> u8 { std::convert::identity(1) }'')
     prepare = None \<and>
   Option.bind (sample_source ''use other::Box; fn f() -> u8 { *Box::new(1u8) }'') prepare = None"
  by eval

lemma primitive_name_shadowing:
  "list_all (\<lambda>src. case Option.bind (sample_source src) prepare of
      Some (Crate _ [Module [] items]) \<Rightarrow>
        (case last items of IFn (FnDecl _ _ _ (Body [] (Some (Expr _ (Some (TyInt U16)))))) \<Rightarrow> True
        | _ \<Rightarrow> False)
    | _ \<Rightarrow> False)
    [''type u8 = u16; fn f() -> u8 { 255 + 1 }'',
     ''type r#u8 = u16; fn f() -> u8 { 255 + 1 }'',
     ''mod widths { pub type Wide = u16; } use widths::Wide as u8; fn f() -> u8 { 255 + 1 }'',
     ''mod widths { pub type u8 = u16; } use widths::*; fn f() -> u8 { 255 + 1 }'']"
  by eval

lemma value_imports_preserve_primitive_types:
  "list_all (\<lambda>src. Option.bind (sample_source src) prepare \<noteq> None)
    [''mod m { pub fn width() {} } use m::*; pub fn f() -> u8 { 7 }'',
     ''mod m { pub fn width() {} } use m::width as u8; pub fn f() -> u8 { 7 }'',
     ''mod m { pub mod u8 {} } use m::u8; pub fn f() -> u8 { 7 }'',
     ''mod m {} use m::*; pub fn f() -> u8 { 7 }'']"
  by eval

lemma panic_macro_origin:
  "Option.bind (sample_source ''use std::println as panic; fn f() -> u8 { panic!(); 7 }'') prepare = None \<and>
   Option.bind (sample_source
     ''mod std { pub use ::std::println as panic; } mod sub { use crate::std::panic; fn f() -> u8 { panic!(); 7 } }'')
     prepare = None \<and>
   Option.bind (sample_source ''use ::std::panic; fn f() -> u8 { panic!() }'') prepare \<noteq> None \<and>
   Option.bind (sample_source ''use core::panic; fn f() -> u8 { panic!() }'') prepare \<noteq> None \<and>
   Option.bind (sample_source ''fn panic() {} fn f() -> u8 { panic!() }'') prepare \<noteq> None"
  by eval

lemma unsupported_literal_lint_rejected:
  "Option.bind (sample_source ''#[allow(overflowing_literals)] fn f() -> u8 { 256 }'') prepare = None \<and>
   Option.bind (sample_source ''#![allow(overflowing_literals)] fn f() -> u8 { 256 }'') prepare = None"
  by eval

lemma if_let_chains_outside_mono:
  "(case sample_source ''fn f() -> u8 { if let Some(x) = Some(1u8) && x == 1 { x } else { 0 } }'' of
     Some c \<Rightarrow> \<not> wf_mono_crate c \<and> prepare c = None
   | None \<Rightarrow> False)"
  by eval

lemma compound_assignment_requires_writable_binding:
  "Option.bind (sample_source ''fn f(x: u8) -> u8 { x += 1; x }'') prepare = None \<and>
   Option.bind (sample_source ''fn f(mut x: u8) -> u8 { x += 1; x }'') prepare \<noteq> None"
  by eval

lemma bad_operand_rejected:
  "Option.bind (sample_source ''fn f(x: u32) -> bool { x && true }'') prepare = None"
  by eval

lemma infer_across_statements:
  "(case Option.bind (sample_source ''fn f() { let x = 1; let y: u8 = x; }'') prepare of
      Some (Crate _ [Module _ [IFn (FnDecl _ _ _ (Body
          [SLet _ _ (Some (Expr _ (Some (TyInt U8)))), SLet _ _ (Some (Expr _ (Some (TyInt U8))))] None))]]) \<Rightarrow> True
    | _ \<Rightarrow> False)" by eval

lemma infer_branch_order:
  "list_all (\<lambda>s. case Option.bind (sample_source s) prepare of
      Some (Crate _ [Module _ [IFn (FnDecl _ _ _ (Body
          [SLet _ _ (Some (Expr _ (Some (TyInt U8))))] None))]]) \<Rightarrow> True | _ \<Rightarrow> False)
     [''fn f(c: bool) { let x = if c { 1 } else { 2u8 }; }'',
      ''fn f(c: bool) { let x = if c { 2u8 } else { 1 }; }'',
      ''fn f(c: bool) { let x = match c { true => 1, false => 2u8 }; }'',
      ''fn f(c: bool) { let x = match c { true => 2u8, false => 1 }; }'']"
  by eval

lemma infer_clone_borrowed_literal:
  "(case Option.bind (sample_source ''fn f() -> u8 { (&1).clone() }'') prepare of
      Some (Crate _ [Module _ [IFn (FnDecl _ _ _ (Body [] (Some
          (Expr (EMethod (Expr (EBorrow Shared (Expr _ (Some (TyInt U8))))
                     (Some (TyRef None Shared (TyInt U8)))) _ [] [] target) (Some (TyInt U8))))))]]) \<Rightarrow> target = Some [SYM_CLONE]
    | _ \<Rightarrow> False)" by eval

lemma dead_branch_literal_overflow:
  "Option.bind (sample_source ''fn f() -> u8 { if false { 256u8 } else { 0 } }'') prepare = None"
  by eval

lemma minimum_signed_literal:
  "Option.bind (sample_source ''fn f() -> i8 { -128i8 }'') prepare \<noteq> None"
  by eval

lemma range_pattern_literal_bounds:
  "let ge = build_genv (Crate initial_symtab [])
   in pattern_types ge (PRange (Some (LInt 0 (Some U8))) Closed (Some (LInt 255 None))) (TyInt U8) = Some [] \<and>
      pattern_types ge (PRange (Some (LInt 0 (Some U8))) Closed (Some (LInt 256 None))) (TyInt U8) = None"
  by eval

lemma inherent_clone_shadowing:
  "let prefix = ''#[derive(Clone)] struct S; impl S { fn clone(x: &S) -> S { panic!() } } ''
   in Option.bind (sample_source (prefix @ ''fn f(s: S) -> S { s }'')) prepare \<noteq> None \<and>
      Option.bind (sample_source (prefix @ ''fn f(s: S) -> S { s.clone() }'')) prepare = None \<and>
      Option.bind (sample_source
        ''#[derive(Clone)] struct S; impl S { fn clone(self: &S) -> S { panic!() } } fn f(s: S) -> S { s.clone() }'')
        prepare = None"
  by eval

lemma mutable_assignment_places:
  "list_all (\<lambda>s. Option.bind (sample_source s) prepare \<noteq> None)
    [''fn f() -> u8 { let mut x = 1; x = 2; x }'',
     ''fn f(r: &mut u8) { *r = 2; }'',
     ''fn f() -> u8 { let mut b = Box::new(1); *b = 2; *b }'',
     ''fn f() -> u8 { let mut p = (1, false); p.0 = 2; p.0 }'',
     ''fn f(r: &mut (u8, u8)) { r.0 = 1; }'']"
  by eval

lemma immutable_assignment_rejected:
  "list_all (\<lambda>s. Option.bind (sample_source s) prepare = None)
    [''fn f() { let x = 1u8; x = 2; }'', ''fn f(x: u8) { x = 1; }'',
     ''fn f(r: &u8) { *r = 1; }'', ''fn f(r: &(u8, u8)) { r.0 = 1; }'',
     ''fn f() { let b = Box::new(1u8); *b = 2; }'',
     ''fn f() { let p = (1u8, false); p.0 = 2; }'']"
  by eval

lemma immutable_delayed_initialization:
  "Option.bind (sample_source ''fn f() -> u8 { let x: u8; x = 1; x }'') prepare \<noteq> None \<and>
   Option.bind (sample_source ''fn f() { let x: u8; x += 1; }'') prepare = None \<and>
   Option.bind (sample_source ''fn f() { let x: u8; x = 1; x = 2; }'') prepare = None"
  by eval

definition resolve_sample :: "string \<Rightarrow> crate option" where
  "resolve_sample s = do { c \<leftarrow> sample_source s; resolve_crate (build_genv c) c }"

lemma explicit_item_shadows_glob:
  "(case resolve_sample
       ''mod m { pub fn n() -> u8 { 1 } } use m::*; fn n() -> u8 { 2 } fn f() -> u8 { n() }''
    of Some (Crate tab [Module _ [_,_,_,IFn f]]) \<Rightarrow>
         resolved_edges (IFn f) = map (\<lambda>n. [n]) (option_list (lookup_symbol tab (source_bytes ''n'')))
     | _ \<Rightarrow> False)" by eval

lemma overlapping_globs_are_ambiguous:
  "resolve_sample
     ''mod a { pub fn n() -> u8 { 1 } } mod b { pub fn n() -> u8 { 2 } } use a::*; use b::*; fn f() -> u8 { n() }'' = None \<and>
   resolve_sample
     ''mod a { pub enum A { Ready } } mod b { pub enum B { Ready } } use a::A::*; use b::B::*; fn f(x: a::A) -> u8 { match x { Ready => 0 } }'' = None"
  by eval

lemma relative_imports_and_associated_aliases:
  "resolve_sample
     ''mod a { pub fn n() -> u8 { 1 } pub mod b { use super::n; pub fn f() -> u8 { n() } } }'' \<noteq> None \<and>
   resolve_sample
     ''mod m { pub struct S; impl S { pub fn make() -> S { S } } } type Alias = m::S; fn f() -> Alias { Alias::make() }'' \<noteq> None"
  by eval

lemma alias_owner_prefers_explicit_type:
  "(do { c \<leftarrow> resolve_sample
     ''mod m { pub struct A; impl A { pub fn make() -> u8 { 1 } } } use m::*; struct S; impl S { fn make() -> u8 { 2 } } type A = S; type B = A; fn f() -> u8 { B::make() }'';
     name \<leftarrow> named_entry c [''f''];
     owner \<leftarrow> named_entry c [''S'',''make''];
     f \<leftarrow> map_of (fn_table (build_genv c)) name;
     Some (resolved_edges (IFn f) = [owner]) }) = Some True"
  by eval

lemma duplicate_resolution_bindings:
  "resolve_sample ''fn f() -> u8 { fn h() -> u8 { 1 } fn h() -> u8 { 2 } h() }'' = None \<and>
   resolve_sample ''fn f() -> u8 { let (x, x) = (1, 2); x }'' = None"
  by eval

fun checked_slot :: "expr \<Rightarrow> bool list \<Rightarrow> bool" where
  "checked_slot (Expr k ann) children = (ann \<noteq> None \<and> list_all id children \<and> (case k of
      EVar (Raw _) \<Rightarrow> False | EVar (Gen _) \<Rightarrow> False | EPath p _ \<Rightarrow> resolved_path p \<noteq> None
    | ECtor p _ _ \<Rightarrow> resolved_path p \<noteq> None | EStruct p _ _ \<Rightarrow> resolved_path p \<noteq> None
    | EMethod _ _ _ _ target \<Rightarrow> target \<noteq> None | _ \<Rightarrow> True))"

fun complete_item :: "item \<Rightarrow> bool" where
  "complete_item (IFn f) = list_all id (fold_fn_decl checked_slot f)"
| "complete_item (IConst _ _ _ e) = fold_expr checked_slot e"
| "complete_item (IImpl _ _ _ _ _ fs) = (list_all is_method fs \<and> list_all (list_all id \<circ> fold_fn_decl checked_slot) (impl_functions fs))"
| "complete_item (IMod _ _ xs) = all_opt (list_all complete_item) xs"
| "complete_item _ = True"

fun complete_crate :: "crate \<Rightarrow> bool" where
  "complete_crate (Crate tab ms) = list_all (\<lambda>md. case md of Module m xs \<Rightarrow> list_all complete_item xs) ms"

lemma inline_entry_with_polymorphic_sibling:
  "(do { c \<leftarrow> sample_source
       ''mod m { fn generic<T>(x: T) -> T { x } struct S; impl S { fn value() -> u32 { 4 } } pub fn f() -> u32 { S::value() } }'';
       p \<leftarrow> named_entry c [''m'',''f'']; selected \<leftarrow> select_entries [p] c;
       annotated \<leftarrow> prepare selected; Some (wf_mono_crate annotated \<and> complete_crate annotated) }) = Some True"
  by eval

lemma raw_unit_constructor_import:
  "(case Option.bind (sample_source
     ''enum E { A, B } use crate::E::A as Short; fn f(x: E) -> bool { match x { Short => true, _ => false } }'') prepare of
     Some (Crate _ [Module _ [_,_,IFn (FnDecl _ _ _ (Body [] (Some
       (Expr (EMatch _ (Arm (PCtor (PathRef [s] (Some [e,a])) None) _ _ # _)) _))))]]) \<Rightarrow> s \<noteq> a
    | _ \<Rightarrow> False)" by eval


lemma constructor_pattern_shapes:
  "let check = (\<lambda>arms. do {
      c \<leftarrow> sample_source (''enum E { Ready, Empty(), Value(u8) } use crate::E::Ready; use crate::E::Empty; fn f(x: E) -> u8 { match x { '' @ arms @ '' } }'');
      let ge = build_genv c;
      Some (map_option print_crate (Option.bind (resolve_crate ge c) (elaborate_crate ge)), print_crate c) })
   in (case check ''Ready => 0, Empty() => 1, E::Value(v) => v'' of
       Some (Some printed,original) \<Rightarrow> printed = original | _ \<Rightarrow> False) \<and>
      list_all (\<lambda>arms. map_option fst (check arms) = Some None)
        [''E::Ready() => 0, _ => 1'', ''E::Empty => 0, _ => 1'', ''Empty => 0, _ => 1'']"
  by eval

definition corpus_checks :: "bool \<Rightarrow> (integer list list \<times> integer list) list \<Rightarrow> bool list" where
  "corpus_checks tree sources = (case parse_crate (map (map_prod (map import_octets) import_octets) sources)
    of None \<Rightarrow> [] | Some c \<Rightarrow> (let chosen = (if tree then flag_program c else Some c);
        resolved = Option.bind chosen (\<lambda>p. resolve_crate (build_genv p) p);
        typed = Option.bind chosen prepare
      in [chosen \<noteq> None, resolved \<noteq> None, map_option (\<lambda>c. complete_crate c \<and> wf_mono_crate c) typed = Some True,
          map_option print_crate chosen = map_option print_crate typed,
          (if tree then (case named_entry c [''IntegratedTree_Test'',''ftree_height''] of
             Some p \<Rightarrow> select_entries [p] c = None | None \<Rightarrow> False) else True)]))"

ML \<open>
local
  fun check tree relative =
    let
      val root = File.full_path (Resources.master_directory @{theory}) (Path.explode relative);
      val inputs = Rustlight_Import.inputs root
        |> map (fn (names,file) => (map Rustlight_Import.octets names, Rustlight_Import.octets (File.read file)));
      val results = @{code corpus_checks} tree inputs;
      val labels = ["entry selection", "resolution", "annotation completeness", "printed bytes", "generic dependency"];
      val _ = if length labels = length results then () else error ("Could not parse " ^ relative);
    in ListPair.appEq (fn (label, ok) => if ok then () else error (relative ^ ": " ^ label)) (labels, results) end;
in
  val _ = check false "../../fixtures/bench_l0";
  val _ = check true "../../../../RustLightOA/tests/fixtures/integrated_tree";
end
\<close>

end
