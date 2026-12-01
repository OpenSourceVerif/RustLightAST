// Exercise the generated RustLight AST on two straight-line ownership fixtures.
use isabelle_exported::{Bytes, RustLight as code};
use rustlight_frontend::{parse, print};

fn rewrite_first_function(source: &[u8]) -> String {
    let (symbols, module) = parse(source).expect("fixture must parse");
    let code::Module::Module(path, mut items) = module;
    let Some(code::Item::IFn(code::FnDecl::FnDecl(attrs, vis, sig, body))) = items.pop() else {
        panic!("expected the fixture's function");
    };
    let code::FnSig::FnSig(_, _, params, _, _) = &sig;
    let mut params = params.clone();
    let Some((code::Pat::PRawIdent(parameter), _)) = params.pop() else {
        panic!("expected a by-value parameter");
    };

    let code::Blk::Body(statements, tail) = *body;
    let code::Option::Some(expr) = *tail else {
        panic!("expected a tail expression");
    };
    let code::Expr::Expr(kind, annotation) = expr;
    let tail = match *kind {
        code::Ekind::EMethod(receiver, method, types, args, _)
            if method == code::sym_clone()
                && types.clone().pop().is_none()
                && args.clone().pop().is_none()
                && matches!(&*receiver,
                    code::Expr::Expr(kind, _)
                        if matches!(&**kind, code::Ekind::EVar(code::Ident::Raw(name)) if name == &parameter)) =>
        {
            *receiver
        }
        other => code::Expr::Expr(Box::new(other), annotation),
    };

    let body = code::Blk::Body(statements, Box::new(code::Option::Some(tail)));
    let f = code::Item::IFn(code::FnDecl::FnDecl(attrs, vis, sig, Box::new(body)));
    let result = code::Module::Module(path, Bytes::List::cons(f, items));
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
