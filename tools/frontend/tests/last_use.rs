// Exercise the generated RustLight AST on two straight-line ownership fixtures.
use isabelle_exported::{
    Bytes,
    RL_Ident::{Ident, sym_clone},
    RL_Syntax::{Blk, Ekind, Expr, FnDecl, FnSig, Item, Module, Pat},
    RustLight::Option as HolOption,
};
use rustlight_frontend::{parse, print};

fn rewrite_first_function(source: &[u8]) -> String {
    let (symbols, module) = parse(source).expect("fixture must parse");
    let Module::Module(path, mut items) = module;
    let Some(Item::IFn(FnDecl::FnDecl(attrs, vis, sig, body))) = items.pop() else {
        panic!("expected the fixture's function");
    };
    let FnSig::FnSig(_, _, params, _, _) = &sig;
    let mut params = params.clone();
    let Some((Pat::PRawIdent(parameter), _)) = params.pop() else {
        panic!("expected a by-value parameter");
    };

    let Blk::Body(statements, tail) = *body;
    let HolOption::Some(expr) = *tail else {
        panic!("expected a tail expression");
    };
    let Expr::Expr(kind, annotation) = expr;
    let tail = match *kind {
        Ekind::EMethod(receiver, method, types, args, _)
            if method == sym_clone()
                && types.clone().pop().is_none()
                && args.clone().pop().is_none()
                && matches!(&*receiver,
                    Expr::Expr(kind, _)
                        if matches!(&**kind, Ekind::EVar(Ident::Raw(name)) if name == &parameter)) =>
        {
            *receiver
        }
        other => Expr::Expr(Box::new(other), annotation),
    };

    let body = Blk::Body(statements, Box::new(HolOption::Some(tail)));
    let f = Item::IFn(FnDecl::FnDecl(attrs, vis, sig, Box::new(body)));
    let result = Module::Module(path, Bytes::List::cons(f, items));
    String::from_utf8(print(symbols, result)).unwrap()
}

#[test]
fn moves_the_final_owned_parameter() {
    let printed =
        rewrite_first_function(b"fn f(x: String) -> String { let earlier = x.clone(); x.clone() }");
    assert!(printed.contains("let earlier = x.clone(); x }"));
    assert_eq!(printed.matches(".clone()").count(), 1);
}

#[test]
fn keeps_the_clone_of_a_different_symbol() {
    let printed = rewrite_first_function(b"fn f(x: String, y: String) -> String { y.clone() }");
    assert!(printed.contains("{ y.clone() }"));
}

#[test]
fn symbol_and_projection_indices_stop_at_the_u64_limit() {
    use isabelle_exported::{RL_Ident::Member, RustLight_Index};
    use num_bigint::BigInt;

    let last = BigInt::from(u64::MAX);
    assert!(matches!(
        RustLight_Index::checked(last.clone()),
        HolOption::Some(u64::MAX)
    ));
    assert!(matches!(
        RustLight_Index::checked(last + 1),
        HolOption::None
    ));
    assert!(matches!(RustLight_Index::next(u64::MAX), HolOption::None));
    let _ = (Ident::Raw(u64::MAX), Member::TupleIdx(u64::MAX));
    assert!(parse(b"fn f(x: T) { x.18446744073709551615 }").is_some());
    assert!(parse(b"fn f(x: T) { x.18446744073709551616 }").is_none());
}
