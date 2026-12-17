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
