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

// Exercise the generated parser and printer directly, without Stage 2's
// opaque-item fallback. Rust checks inference, ownership and panic payloads.
#[test]
fn reprinted_calls_keep_inference_and_display() {
    // Recursive debug exports need more than libtest's default thread stack.
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(check_reprinted_module)
        .unwrap()
        .join()
        .unwrap();
}

fn check_reprinted_module() {
    use std::{fs, process::Command};
    let source = br#"
pub enum L<A,B>{Left(A),Right(B)}
pub fn make<T>()->L<T,bool>{L::Right(true)}
pub fn decode(x:u8)->L<u8,u8>{L::Left(x)}
pub fn fixed(x:u8)->u8{match decode(x){L::<_,u8>::Left(a)=>a,L::<u8,_>::Right(b)=>b}}
pub fn f<A,B>(x:L<A,B>)->bool{match make(){L::<A,_>::Left(_)=>true,L::Right(_)=>false}}
pub fn show(x:&str){let y=x; panic!("{}", y)}
pub fn show_number(x:usize){panic!("{}", x)}
pub enum Bytes { End, Cons(u8, Box<Bytes>) }
pub fn generated(mut x:Bytes){
    let mut abort_message = std::string::String::new();
    while let Bytes::Cons(b,t) = x { abort_message.push(char::from(b)); x = *t; }
    panic!("{}",abort_message)
}
"#;
    let Opt::Some((tab, tree)) = parse_module(initial_symtab(), List::from_source(source)) else {
        panic!("parse computed match and formatted panic")
    };
    let mut printed = print_module(tab.clone(), tree);
    assert!(matches!(parse_module(tab, printed.clone()), Opt::Some(_)));
    let mut bytes = Vec::new();
    while let Some(b) = printed.pop() {
        bytes.push(b);
    }
    let text = String::from_utf8(bytes).unwrap();
    assert_eq!(text.matches("identity").count(), 1, "{text}");
    assert_eq!(text.matches("to_string").count(), 2, "{text}");
    let caller = r#"
fn main() {
    assert!(!f(L::<u8,bool>::Left(1)));
    assert_eq!(fixed(37), 37);
    let bytes=Bytes::Cons(97,Box::new(Bytes::End));
    let err=std::panic::catch_unwind(||generated(bytes)).unwrap_err();
    assert_eq!(err.downcast_ref::<String>().unwrap(),"a");
    let s = String::from("borrow");
    let err = std::panic::catch_unwind(|| show(&s)).unwrap_err();
    assert_eq!(err.downcast_ref::<String>(), Some(&s));
    let err = std::panic::catch_unwind(|| show_number(42)).unwrap_err();
    assert_eq!(err.downcast_ref::<String>().unwrap(), "42");
}
"#;
    let dir = std::env::temp_dir().join(format!("rustlight-reprint-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("probe.rs"), format!("{text}\n{caller}")).unwrap();
    let out = Command::new("rustc")
        .current_dir(&dir)
        .args(["--edition=2024", "probe.rs"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{text}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        Command::new(dir.join("probe"))
            .output()
            .unwrap()
            .status
            .success()
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn unsupported_witnesses_are_not_silently_erased() {
    for src in [
        "fn g() { let PhantomData::<u32> = PhantomData; }",
        "fn g(x:L<u16,bool>) { let x=make(); match x{L::<u8,_>::Left(_)=>true,_=>false} }",
        "fn g(){match make(){L::<u8,_>::Left(_)=>true,_=>false}}",
        "fn make<T>() -> &'static L<T,bool>{panic!()} fn g(){match make(){L::<u8,_>::Left(_)=>true,_=>false}}",
    ] {
        assert!(
            matches!(
                parse_module(initial_symtab(), List::from_source(src.as_bytes())),
                Opt::None
            ),
            "{src}"
        );
    }
}

#[test]
fn numeric_wrapper_attributes_and_anonymous_import() {
    // Avoid the small libtest thread stack in unoptimized generated parsers.
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(check_wrapper_syntax)
        .unwrap()
        .join()
        .unwrap();
}

fn check_wrapper_syntax() {
    use isabelle_exported::ast::{Attr, Derive, FnDecl, Item, UseTree};
    use std::{fs, process::Command};
    fn check_nodes(Module::Module(_, mut items): Module) {
        let Some(Item::IUse(_, UseTree::UPath(_, fmt))) = items.pop() else { panic!("std") };
        let UseTree::UPath(_, name) = *fmt else { panic!("fmt") };
        assert!(matches!(*name, UseTree::URename(_, _)));

        let Some(Item::IStruct(mut attrs, ..)) = items.pop() else { panic!("wrapper") };
        assert!(matches!(attrs.pop(), Some(Attr::ReprTransparent)));
        let Some(Attr::Derive(mut ds)) = attrs.pop() else { panic!("derive") };
        assert!(matches!(ds.pop(), Some(Derive::DPartialEq)));
        assert!(matches!(ds.pop(), Some(Derive::DEq)));
        assert!(matches!(ds.pop(), Some(Derive::DPartialOrd)));
        assert!(matches!(ds.pop(), Some(Derive::DOrd)));
        assert!(ds.pop().is_none() && attrs.pop().is_none());

        let Some(Item::IAttributed(mut attrs, inner)) = items.pop() else { panic!("cfg") };
        assert!(matches!(attrs.pop(), Some(Attr::CfgTest)));
        let Item::IMod(_, _, body) = *inner else { panic!("module") };
        let Opt::Some(mut children) = *body else { panic!("inline module") };
        let Some(Item::IFn(FnDecl::FnDecl(mut attrs, ..))) = children.pop() else { panic!("test") };
        assert!(matches!(attrs.pop(), Some(Attr::TestAttr)));
        assert!(children.pop().is_none() && items.pop().is_none());
    }
    let src = br#"
use std::fmt::Write as _;
#[repr(transparent)]
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct Int(pub(crate) i128);
#[cfg(test)]
mod tests { #[test] fn probe() {} }
"#;
    let Opt::Some((tab, tree)) = parse_module(initial_symtab(), List::from_source(src))
        else { panic!("attributes and alias") };
    check_nodes(tree.clone());
    let mut printed = print_module(tab.clone(), tree);
    let Opt::Some((_, again)) = parse_module(tab, printed.clone())
        else { panic!("reparse attributes and alias") };
    check_nodes(again);
    let mut bytes = Vec::new();
    while let Some(b) = printed.pop() {
        bytes.push(b);
    }
    let text = String::from_utf8(bytes).unwrap();
    assert!(text.contains("Write as _;"), "{text}");
    let dir = std::env::temp_dir().join(format!("rustlight-wrapper-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("wrapper.rs"), text).unwrap();
    let compile = Command::new("rustc")
        .current_dir(&dir)
        .args(["--edition=2024", "--test", "wrapper.rs"])
        .output()
        .unwrap();
    assert!(compile.status.success(), "{}", String::from_utf8_lossy(&compile.stderr));
    let tests = Command::new(dir.join("wrapper")).args(["--list"]).output().unwrap();
    assert!(tests.status.success());
    assert!(String::from_utf8_lossy(&tests.stdout).contains("tests::probe: test"));
    fs::remove_dir_all(dir).unwrap();

    for bad in [
        "fn _() {}",
        "use _;",
        "use name as self;",
        "#[repr(transparent, C)] struct S(i32);",
        "#[cfg(test, bogus)] mod tests {}",
    ] {
        assert!(matches!(parse_module(initial_symtab(), List::from_source(bad.as_bytes())), Opt::None), "{bad}");
    }
}

#[test]
fn declarative_macro_rules_and_item_invocations() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(check_macro_trees)
        .unwrap()
        .join()
        .unwrap();
}

fn check_macro_trees() {
    use isabelle_exported::ast::{Delim, Item, LexKind, Lexeme, MacroItem};
    use std::{fs, process::Command};
    fn bytes(mut list: List<u8>) -> Vec<u8> {
        let mut result = Vec::new();
        while let Some(c) = list.pop() {
            result.push(c);
        }
        result
    }
    fn inspect(Module::Module(_, mut items): Module) {
        let Some(Item::IMacro(MacroItem::MacroRules(name, mut matcher, mut expansion))) = items.pop()
            else { panic!("expected a macro rule") };
        assert_eq!(bytes(name), b"wrapper");
        let Some(Lexeme::Atom(LexKind::PunctTok, dollar)) = matcher.pop()
            else { panic!("expected matcher variable") };
        assert_eq!(bytes(dollar), b"$");
        let Some(Lexeme::Atom(LexKind::NameTok, field)) = matcher.pop()
            else { panic!("expected a metavariable name") };
        assert_eq!(bytes(field), b"name");
        let mut tuple = false;
        while let Some(tt) = expansion.pop() {
            if let Lexeme::Group(Delim::Round, mut fields) = tt {
                tuple = matches!(fields.pop(), Some(Lexeme::Atom(LexKind::NameTok, _)));
            }
        }
        assert!(tuple);
        let Some(Item::IMacro(MacroItem::MacroInvocation(call, mut args))) = items.pop()
            else { panic!("expected a parenthesized invocation") };
        assert_eq!(bytes(call), b"wrapper");
        let Some(Lexeme::Atom(LexKind::NameTok, arg)) = args.pop() else { panic!("argument") };
        assert_eq!(bytes(arg), b"Counter");
        assert!(matches!(items.pop(), Some(Item::IMacro(MacroItem::MacroRules(..)))));
        assert!(matches!(items.pop(), Some(Item::IMacro(MacroItem::MacroInvocation(..)))));
        assert!(items.pop().is_none());
    }
    let source = br#"
macro_rules! wrapper {
    ($name:ident, $payload:ty) => { pub struct $name(pub $payload); };
}
wrapper!(Counter, u128);
macro_rules! indexed {
    ($name:ident, |$x:ident| $body:expr) => {
        pub fn $name(value: Counter) -> Counter {
            let $x = value.0;
            Counter($body)
        }
    }
}
indexed!(flip, |x| x ^ 1u128.checked_shl(3).unwrap_or(0));
"#;
    let Opt::Some((tab, tree)) = parse_module(initial_symtab(), List::from_source(source))
        else { panic!("parse macro items") };
    inspect(tree.clone());
    let printed = print_module(tab.clone(), tree);
    let Opt::Some((again, tree)) = parse_module(tab, printed.clone())
        else { panic!("reparse macro items") };
    inspect(tree.clone());
    let mut text = bytes(printed);
    assert_eq!(text, bytes(print_module(again, tree)));
    text.extend_from_slice(b"\nfn main(){assert_eq!(flip(Counter(2)).0, 10);}\n");
    let dir = std::env::temp_dir().join(format!("rustlight-macro-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("sample.rs"), text).unwrap();
    let out = Command::new("rustc")
        .current_dir(&dir)
        .args(["--edition=2024", "sample.rs"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(Command::new(dir.join("sample")).status().unwrap().success());
    fs::remove_dir_all(dir).unwrap();
    for bad in [
        "macro_rules! bad { ($x:ident) -> { $x } }",
        "macro_rules! bad { ($x:ident) => { $x }; garbage }",
        "call!(x)",
        "call!(x];",
        "pub call!(x);",
        "fn!(x);",
    ] {
        assert!(matches!(parse_module(initial_symtab(), List::from_source(bad.as_bytes())), Opt::None), "{bad}");
    }
}

#[test]
fn associated_items_generic_impl_and_receivers() {
    std::thread::Builder::new()
        .stack_size(128 * 1024 * 1024)
        .spawn(check_impl_trees)
        .unwrap()
        .join()
        .unwrap();
}
fn check_impl_trees() {
    use isabelle_exported::ast::{FnDecl, FnSig, IntTy, Item, Pat, Ty, Vis};
    use std::{fs, process::Command};
    fn check_nodes(Module::Module(_, mut items): Module) {
        assert!(matches!(items.pop(), Some(Item::IStruct(..))));
        let Some(Item::IImpl(_, _, Opt::Some(Ty::TyAdt(_, mut args)), Ty::TyInt(IntTy::U128), _, mut body)) =
            items.pop()
        else {
            panic!("generic trait")
        };
        assert!(matches!(args.pop(), Some(Ty::TyAdt(..))));
        assert!(args.pop().is_none());
        assert!(matches!(body.pop(), Some(Item::IFn(_))));
        let Some(Item::IImpl(_, _, Opt::Some(Ty::TyAdt(..)), _, _, mut body)) = items.pop() else {
            panic!("Sub")
        };
        assert!(matches!(
            body.pop(),
            Some(Item::IAlias(Vis::Priv, _, _, _, _))
        ));
        let Some(Item::IFn(FnDecl::FnDecl(_, _, FnSig::FnSig(_, _, mut ps, _, _), _))) = body.pop()
        else {
            panic!("method")
        };
        assert!(matches!(ps.pop(), Some((Pat::PRawIdent(_), _))));
        assert!(ps.pop().is_some() && ps.pop().is_none());
        let Some(Item::IImpl(_, _, Opt::None, _, _, mut body)) = items.pop() else {
            panic!("inherent")
        };
        assert!(matches!(body.pop(), Some(Item::IConst(..))));
        let Some(Item::IFn(FnDecl::FnDecl(_, _, FnSig::FnSig(_, _, mut ps, _, _), _))) = body.pop()
        else {
            panic!("borrowed receiver")
        };
        assert!(matches!(ps.pop(), Some((Pat::PRawIdent(_), Ty::TyRef(..)))));
        assert!(items.pop().is_none());
    }
    let src = br#"
struct Count(u128);
impl From<Count> for u128 { fn from(value: Count) -> u128 { value.0 } }
impl std::ops::Sub for Count {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        if self.0 <= rhs.0 { Self::ZERO } else { Self(self.0 - rhs.0) }
    }
}
impl Count {
    const ZERO: Self = Self(0);
    fn value(&self) -> u128 { self.0 }
}
"#;
    let Opt::Some((tab, tree)) = parse_module(initial_symtab(), List::from_source(src)) else {
        panic!("parse impl")
    };
    check_nodes(tree.clone());
    let printed = print_module(tab.clone(), tree);
    let Opt::Some((again, tree)) = parse_module(tab, printed.clone()) else {
        panic!("reparse impl")
    };
    check_nodes(tree.clone());
    fn bytes(mut src: List<u8>) -> Vec<u8> {
        let mut out = vec![];
        while let Some(x) = src.pop() {
            out.push(x);
        }
        out
    }
    let mut text = bytes(printed);
    assert_eq!(text, bytes(print_module(again, tree)));
    text.extend_from_slice(b"\nfn main(){assert_eq!((Count(1)-Count(2)).value(),0);assert_eq!(u128::from(Count(9)-Count(3)),6);}\n");
    let dir = std::env::temp_dir().join(format!("rustlight-impl-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("sample.rs"), &text).unwrap();
    let out = Command::new("rustc")
        .current_dir(&dir)
        .args(["--edition=2024", "sample.rs"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&text),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(Command::new(dir.join("sample")).status().unwrap().success());
    fs::remove_dir_all(dir).unwrap();
    // A real method forces the normalization path. The same tokens
    // in a macro transcriber and a macro argument must remain data.
    let nested = br#"mod test {
        macro_rules! emit { () => { impl A { fn f(self) {} } } }
        consume!(impl A { fn f(self) {} });
        impl A { fn f(self) {} }
    }"#;
    let Opt::Some((tab, tree)) = parse_module(initial_symtab(), List::from_source(nested))
        else { panic!("mixed macro and impl module") };
    let mixed = String::from_utf8(bytes(print_module(tab, tree))).unwrap();
    let compact: String = mixed.chars().filter(|c| !c.is_whitespace()).collect();
    assert_eq!(compact.matches("fnf(self)").count(), 2, "{mixed}");
    assert_eq!(compact.matches("fnf(self:Self)").count(), 1, "{mixed}");
    for bad in [
        "fn outside(self) {}",
        "impl Trait for T { type Output = ; }",
        "impl X { struct Nested; }",
        "impl Trait for T { use x; }",
        "impl U { fn read(&self x: X) {} }",
    ] {
        assert!(
            matches!(
                parse_module(initial_symtab(), List::from_source(bad.as_bytes())),
                Opt::None
            ),
            "{bad}"
        );
    }
}

#[test]
fn assertion_statement_token_trees() {
    std::thread::Builder::new()
        .stack_size(128 * 1024 * 1024)
        .spawn(check_assertions)
        .unwrap()
        .join()
        .unwrap()
}
fn check_assertions() {
    use isabelle_exported::ast::{Blk, Delim, FnDecl, Item, Lexeme, MacroItem, Stmt};
    use std::{fs, process::Command};
    fn bytes(mut list: List<u8>) -> Vec<u8> {
        let mut v = Vec::new();
        while let Some(b) = list.pop() {
            v.push(b);
        }
        v
    }
    fn inspect(Module::Module(_, mut items): Module) {
        let Some(Item::IFn(FnDecl::FnDecl(_, _, _, block))) = items.pop() else {
            panic!("function")
        };
        let Blk::Body(mut ss, _) = *block;
        let Some(Stmt::SMacro(MacroItem::MacroInvocation(s, mut args))) = ss.pop() else {
            panic!("assertion")
        };
        assert_eq!(bytes(s), b"assert");
        assert!(matches!(args.pop(), Some(Lexeme::Group(Delim::Round, _))));
        let Some(Stmt::SMacro(MacroItem::MacroInvocation(s, _))) = ss.pop() else {
            panic!("equality")
        };
        assert_eq!(bytes(s), b"assert_eq");
        assert!(ss.pop().is_none());
    }
    let src = b"fn test(x:u128) { assert!((x == 3)); assert_eq!((x, x + 1), (3, 4)); }";
    let Opt::Some((tab, tree)) = parse_module(initial_symtab(), List::from_source(src)) else {
        panic!("parse")
    };
    inspect(tree.clone());
    let printed = print_module(tab.clone(), tree);
    let Opt::Some((again, tree)) = parse_module(tab, printed.clone()) else {
        panic!("reparse")
    };
    inspect(tree.clone());
    let mut text = bytes(printed);
    assert_eq!(text, bytes(print_module(again, tree)));
    text.extend_from_slice(
        b"\nfn main(){test(3); assert!(std::panic::catch_unwind(|| test(4)).is_err());}\n",
    );
    let dir = std::env::temp_dir().join(format!("rustlight-assert-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("sample.rs"), text).unwrap();
    let out = Command::new("rustc")
        .current_dir(&dir)
        .args(["--edition=2024", "sample.rs"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(Command::new(dir.join("sample"))
        .output()
        .unwrap()
        .status
        .success());
    fs::remove_dir_all(dir).unwrap();
    for bad in [
        "fn x(){assert!(a)}",
        "fn x(){assert![a];}",
        "fn x(){other!(a);}",
    ] {
        assert!(
            matches!(
                parse_module(initial_symtab(), List::from_source(bad.as_bytes())),
                Opt::None
            ),
            "{bad}"
        );
    }
    assert!(matches!(
        parse_module(
            initial_symtab(),
            List::from_source(b"fn f(){assert(true);}")
        ),
        Opt::Some(_)
    ));
}
