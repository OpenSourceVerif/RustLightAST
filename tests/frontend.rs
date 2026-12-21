use isabelle_exported::{Bytes::List, RustLight::Option as Opt, ast::Module,
    parser::parse_module, printer::print_module, util::initial_symtab};

#[test]
fn shared_module_type_and_stable_reprint() {
    let src = b"pub fn id(x: bool)->bool{x}";
    let Opt::Some((symbols, tree)) = parse_module(initial_symtab(), List::from_source(src))
    else { panic!("parse") };
    let tree: Module = tree;
    let first = print_module(symbols.clone(), tree);
    let Opt::Some((again, tree)) = parse_module(symbols, first.clone())
    else { panic!("reparse") };
    let mut second = print_module(again, tree);
    let mut bytes = first;
    while let Some(b) = bytes.pop() { assert_eq!(Some(b), second.pop()); }
    assert!(second.pop().is_none());
}

#[test]
fn reject_incomplete_item() {
    assert!(matches!(parse_module(initial_symtab(), List::from_source(b"fn f(")), Opt::None));
}

#[test]
fn generated_tuple_patterns_and_while_let() {
    use isabelle_exported::ast::{Arm, Blk, Ekind, Expr, FnDecl, Item, Pat};
    fn body(input: &[u8]) -> Ekind {
        let Opt::Some((tab, tree)) = parse_module(initial_symtab(), List::from_source(input))
            else { panic!("generated module") };
        let output = print_module(tab.clone(), tree);
        let Opt::Some((_, Module::Module(_, mut items))) = parse_module(tab, output)
            else { panic!("canonical module") };
        let Some(Item::IFn(FnDecl::FnDecl(_, _, _, block))) = items.pop()
            else { panic!("function") };
        let Blk::Body(_, tail) = *block;
        let Opt::Some(Expr::Expr(node, _)) = *tail else { panic!("tail") };
        *node
    }
    let Ekind::EMatch(_, mut arms) = body(
        b"fn f(x: R<bool, bool>) -> bool { match x { R::<_, bool>::Ok(v) => v, R::<bool, _>::Err(_) => false } }"
    ) else { panic!("match") };
    assert!(matches!(arms.pop(), Some(Arm::Arm(Pat::PCtor(..), _, _))));
    assert!(matches!(body(b"fn f(mut x: L) { while let L::Next(t) = x { x = *t; } }"),
        Ekind::ELoop(_)));
    assert!(matches!(parse_module(initial_symtab(), List::from_source(
        b"fn f(x: R) { match x { R::<,>::Ok(v) => v } }")), Opt::None));
}
