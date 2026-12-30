use ::std::convert::identity;
use crate::Arith::abs_int;
use crate::Arith::less_int;
use crate::Arith::nat;
use crate::Arith::nat_of_char;
use crate::Arith::suc;
use crate::Arith::zero_int;
use crate::Bytes::List;
use crate::Fun::comp;
use crate::Fun::id;
use crate::List::append;
use crate::List::find;
use crate::List::mapa;
use crate::List::maps;
use crate::List::nth;
use crate::List::null;
use crate::Map::map_of;
use crate::Option::map_option;
use crate::Product_Type::fst;
use crate::Product_Type::map_prod;
use crate::Product_Type::snd;
use crate::RustLight::Option;
use crate::ast::Arm;
use crate::ast::Attr;
use crate::ast::Blk;
use crate::ast::Bop;
use crate::ast::Bound;
use crate::ast::Crate;
use crate::ast::Delim;
use crate::ast::Derive;
use crate::ast::Ekind;
use crate::ast::Expr;
use crate::ast::Fields;
use crate::ast::FnDecl;
use crate::ast::FnSig;
use crate::ast::Gparam;
use crate::ast::Ident;
use crate::ast::IntTy;
use crate::ast::Item;
use crate::ast::Lexeme;
use crate::ast::LintPath;
use crate::ast::LintSettings;
use crate::ast::Lit;
use crate::ast::Lt;
use crate::ast::MacroItem;
use crate::ast::MacroStringLiteral;
use crate::ast::Member;
use crate::ast::Module;
use crate::ast::Mut;
use crate::ast::Pat;
use crate::ast::PathRef;
use crate::ast::RangeK;
use crate::ast::Stmt;
use crate::ast::Symtab;
use crate::ast::Ty;
use crate::ast::Uop;
use crate::ast::UseTree;
use crate::ast::Vis;
use crate::ast::Wpred;
use crate::parser::int_types;
use crate::parser::lx_close;
use crate::parser::source_bytes;
use crate::parser::source_chars;
use crate::util::equal_int_ty;
use crate::util::macro_literal_spelling;
use crate::util::spelling;
use crate::util::written_path;
use std::rc::Rc;

pub fn text_join (x1ba: List<u8>, xa: List<List<u8>>) -> List<u8> {
    match crate::Bytes::uncons(xa.clone()) {
        Option::None => identity::<List<u8>>(List::nil()),
        Option::Some ((y, ys)) => if null(ys.clone()) {
            y.clone()
        } else {
            append(y.clone(), append(x1ba.clone(), text_join(x1ba.clone(), ys.clone())))
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn comma_join (z: List<List<u8>>) -> List<u8> {
    text_join(identity::<List<u8>>(crate::Bytes::List::literal(b", ")), z.clone())
}

pub fn enclosure (left: List<u8>, right: List<u8>, text: List<u8>) -> List<u8> {
    append(left.clone(), append(text.clone(), right.clone()))
}

pub fn angles (xs: List<List<u8>>) -> List<u8> {
    if null(xs.clone()) {
        identity::<List<u8>>(List::nil())
    } else {
        enclosure(identity::<List<u8>>(crate::Bytes::List::literal(b"<")), identity::<List<u8>>(crate::Bytes::List::literal(b">")), comma_join(xs.clone()))
    }
}

pub fn braces (s: List<u8>) -> List<u8> {
    if crate::Bytes::text_equal(s.clone(), identity::<List<u8>>(List::nil())) {
        identity::<List<u8>>(crate::Bytes::List::literal(b"{}"))
    } else {
        append(identity::<List<u8>>(crate::Bytes::List::literal(b"{ ")), append(s.clone(), identity::<List<u8>>(crate::Bytes::List::literal(b" }"))))
    }
}

pub fn parens (z: List<u8>) -> List<u8> {
    enclosure(identity::<List<u8>>(crate::Bytes::List::literal(b"(")), identity::<List<u8>>(crate::Bytes::List::literal(b")")), z.clone())
}

pub fn newline () -> List<u8> {
    identity::<List<u8>>(crate::Bytes::List::literal(b"\n"))
}

pub fn integer_type_text (t: IntTy) -> List<u8> {
    match find(
        {
            let t_cap = t.clone();
            Rc::new(move |a: (List<u8>, IntTy)| -> bool {
                match a.clone() {
                    (_, u) => equal_int_ty(u.clone(), t_cap.clone()),
                    _ => panic!("non-exhaustive match"),
                }
            }) as Rc<dyn Fn((List<u8>, IntTy)) -> bool>
        },
        int_types()
    ) {
        Option::None => identity::<List<u8>>(List::nil()),
        Option::Some ((s, _)) => s.clone(),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn name_text (tab: Symtab, n: u64) -> List<u8> {
    source_chars(
        match spelling(tab.clone(), n.clone()) {
            Option::None => identity::<List<u8>>(List::nil()),
            Option::Some (a) => id(a.clone()),
            _ => panic!("non-exhaustive match"),
        }
    )
}

pub fn lifetime_text (tab: Symtab, x1: Lt) -> List<u8> {
    match (tab, x1) {
        (_, Lt::LtStatic) => identity::<List<u8>>(crate::Bytes::List::literal(b"'static")),
        (_, Lt::LtAnon) => identity::<List<u8>>(crate::Bytes::List::literal(b"'_")),
        (taba, Lt::LtNamed (n)) => identity::<List<u8>>(crate::Bytes::List::cons(b'\'', name_text(taba.clone(), n.clone()))),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn decimal_text (n: num_bigint::BigInt) -> List<u8> {
    let digit = nth(identity::<List<u8>>(crate::Bytes::List::literal(b"0123456789")), crate::Rust_Numbers::unsigned(n.clone(), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]))).1);
    if n.clone() < crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10])) {
        identity::<List<u8>>(crate::Bytes::List::cons(digit.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::nil())))
    } else {
        append(decimal_text(crate::Rust_Numbers::unsigned(n.clone(), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]))).0), identity::<List<u8>>(crate::Bytes::List::cons(digit.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::nil()))))
    }
}

pub fn tuple_text (xa: List<List<u8>>) -> List<u8> {
    match crate::Bytes::uncons(xa.clone()) {
        Option::None => parens(comma_join(identity::<List<List<u8>>>(List::nil()))),
        Option::Some ((y, ys)) => match crate::Bytes::uncons(ys.clone()) {
            Option::None => parens(append(y.clone(), identity::<List<u8>>(crate::Bytes::List::literal(b",")))),
            Option::Some ((ya, ysa)) => parens(comma_join(identity::<List<List<u8>>>(List::cons(y.clone(), identity::<List<List<u8>>>(List::cons(ya.clone(), ysa.clone())))))),
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn path_text (tab: Symtab, p: List<u64>) -> List<u8> {
    text_join(
        identity::<List<u8>>(crate::Bytes::List::literal(b"::")),
        mapa(
            {
                let tab_cap = tab.clone();
                Rc::new(move |a: u64| -> List<u8> {
                    name_text(tab_cap.clone(), a.clone())
                }) as Rc<dyn Fn(u64) -> List<u8>>
            },
            p.clone()
        )
    )
}

pub fn mut_text (x0: Mut) -> List<u8> {
    match x0 {
        Mut::Shared => identity::<List<u8>>(List::nil()),
        Mut::Mut => identity::<List<u8>>(crate::Bytes::List::literal(b"mut ")),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn type_text (tab: Symtab, x1: Ty) -> List<u8> {
    match (tab, x1) {
        (_, Ty::TyUnit) => identity::<List<u8>>(crate::Bytes::List::literal(b"()")),
        (_, Ty::TyBool) => identity::<List<u8>>(crate::Bytes::List::literal(b"bool")),
        (_, Ty::TyInt (t)) => integer_type_text(t.clone()),
        (_, Ty::TyBigInt) => identity::<List<u8>>(crate::Bytes::List::literal(b"BigInt")),
        (_, Ty::TyStr) => identity::<List<u8>>(crate::Bytes::List::literal(b"str")),
        (_, Ty::TyNever) => identity::<List<u8>>(crate::Bytes::List::literal(b"!")),
        (taba, Ty::TyTuple (p0)) => {
            let ts = *p0;
            tuple_text(
                mapa(
                    {
                        let taba_cap = taba.clone();
                        Rc::new(move |a: Ty| -> List<u8> {
                            type_text(taba_cap.clone(), a.clone())
                        }) as Rc<dyn Fn(Ty) -> List<u8>>
                    },
                    ts.clone()
                )
            )
        },
        (taba, Ty::TyRef (l, m, p0)) => {
            let t = *p0;
            append(
                identity::<List<u8>>(crate::Bytes::List::literal(b"&")),
                append(
                    match l.clone() {
                        Option::None => identity::<List<u8>>(List::nil()),
                        Option::Some (la) => append(lifetime_text(taba.clone(), la.clone()), identity::<List<u8>>(crate::Bytes::List::literal(b" "))),
                        _ => panic!("non-exhaustive match"),
                    },
                    append(mut_text(m.clone()), type_text(taba.clone(), t.clone()))
                )
            )
        },
        (taba, Ty::TyBox (p0)) => {
            let t = *p0;
            append(identity::<List<u8>>(crate::Bytes::List::literal(b"::std::boxed::Box")), angles(identity::<List<List<u8>>>(List::cons(type_text(taba.clone(), t.clone()), identity::<List<List<u8>>>(List::nil())))))
        },
        (taba, Ty::TyRc (p0)) => {
            let t = *p0;
            append(identity::<List<u8>>(crate::Bytes::List::literal(b"::std::rc::Rc")), angles(identity::<List<List<u8>>>(List::cons(type_text(taba.clone(), t.clone()), identity::<List<List<u8>>>(List::nil())))))
        },
        (taba, Ty::TyDynFn (p0, p0a)) => {
            let args = *p0;
            let ret = *p0a;
            append(
                identity::<List<u8>>(crate::Bytes::List::literal(b"dyn Fn")),
                append(
                    parens(
                        comma_join(
                            mapa(
                                {
                                    let taba_cap = taba.clone();
                                    Rc::new(move |a: Ty| -> List<u8> {
                                        type_text(taba_cap.clone(), a.clone())
                                    }) as Rc<dyn Fn(Ty) -> List<u8>>
                                },
                                args.clone()
                            )
                        )
                    ),
                    append(identity::<List<u8>>(crate::Bytes::List::literal(b" -> ")), type_text(taba.clone(), ret.clone()))
                )
            )
        },
        (taba, Ty::TyPhantom (p0)) => {
            let t = *p0;
            append(identity::<List<u8>>(crate::Bytes::List::literal(b"::std::marker::PhantomData")), angles(identity::<List<List<u8>>>(List::cons(type_text(taba.clone(), t.clone()), identity::<List<List<u8>>>(List::nil())))))
        },
        (taba, Ty::TyContainer (p, _, p0)) => {
            let t = *p0;
            append(path_text(taba.clone(), p.clone()), angles(identity::<List<List<u8>>>(List::cons(type_text(taba.clone(), t.clone()), identity::<List<List<u8>>>(List::nil())))))
        },
        (taba, Ty::TyAdt (p, p0)) => {
            let ts = *p0;
            append(
                path_text(taba.clone(), written_path(p.clone())),
                angles(
                    mapa(
                        {
                            let taba_cap = taba.clone();
                            Rc::new(move |a: Ty| -> List<u8> {
                                type_text(taba_cap.clone(), a.clone())
                            }) as Rc<dyn Fn(Ty) -> List<u8>>
                        },
                        ts.clone()
                    )
                )
            )
        },
        (taba, Ty::TySlice (p0)) => {
            let t = *p0;
            enclosure(identity::<List<u8>>(crate::Bytes::List::literal(b"[")), identity::<List<u8>>(crate::Bytes::List::literal(b"]")), type_text(taba.clone(), t.clone()))
        },
        (taba, Ty::TyArray (p0, n)) => {
            let t = *p0;
            enclosure(identity::<List<u8>>(crate::Bytes::List::literal(b"[")), identity::<List<u8>>(crate::Bytes::List::literal(b"]")), append(type_text(taba.clone(), t.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b"; ")), decimal_text(n.clone()))))
        },
        (taba, Ty::TyVar (v)) => name_text(taba.clone(), v.clone()),
        (_, Ty::TySelf) => identity::<List<u8>>(crate::Bytes::List::literal(b"Self")),
        (_, Ty::TyInfer) => identity::<List<u8>>(crate::Bytes::List::literal(b"_")),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn turbofish (tab: Symtab, ts: List<Ty>) -> List<u8> {
    if null(ts.clone()) {
        identity::<List<u8>>(List::nil())
    } else {
        append(
            identity::<List<u8>>(crate::Bytes::List::literal(b"::")),
            angles(
                mapa(
                    {
                        let tab_cap = tab.clone();
                        Rc::new(move |a: Ty| -> List<u8> {
                            type_text(tab_cap.clone(), a.clone())
                        }) as Rc<dyn Fn(Ty) -> List<u8>>
                    },
                    ts.clone()
                )
            )
        )
    }
}

pub fn assoc_path_text (tab: Symtab, p: PathRef, ts: List<Ty>, n: u64) -> List<u8> {
    append(path_text(tab.clone(), written_path(p.clone())), append(turbofish(tab.clone(), ts.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b"::")), name_text(tab.clone(), n.clone()))))
}

pub fn optional_text<A> (prefix: List<u8>, f: Rc<dyn Fn(A) -> List<u8>>, x: Option<A>) -> List<u8> where A: Clone + 'static {
    match x.clone() {
        Option::None => identity::<List<u8>>(List::nil()),
        Option::Some (y) => append(prefix.clone(), (*f)(y.clone())),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn text_direction_escapes () -> List<((u8, u8), List<u8>)> {
    identity::<List<((u8, u8), List<u8>)>>(List::cons(((b'\x80', b'\xAA'), identity::<List<u8>>(crate::Bytes::List::literal(b"202a"))), identity::<List<((u8, u8), List<u8>)>>(List::cons(((b'\x80', b'\xAB'), identity::<List<u8>>(crate::Bytes::List::literal(b"202b"))), identity::<List<((u8, u8), List<u8>)>>(List::cons(((b'\x80', b'\xAC'), identity::<List<u8>>(crate::Bytes::List::literal(b"202c"))), identity::<List<((u8, u8), List<u8>)>>(List::cons(((b'\x80', b'\xAD'), identity::<List<u8>>(crate::Bytes::List::literal(b"202d"))), identity::<List<((u8, u8), List<u8>)>>(List::cons(((b'\x80', b'\xAE'), identity::<List<u8>>(crate::Bytes::List::literal(b"202e"))), identity::<List<((u8, u8), List<u8>)>>(List::cons(((b'\x81', b'\xA6'), identity::<List<u8>>(crate::Bytes::List::literal(b"2066"))), identity::<List<((u8, u8), List<u8>)>>(List::cons(((b'\x81', b'\xA7'), identity::<List<u8>>(crate::Bytes::List::literal(b"2067"))), identity::<List<((u8, u8), List<u8>)>>(List::cons(((b'\x81', b'\xA8'), identity::<List<u8>>(crate::Bytes::List::literal(b"2068"))), identity::<List<((u8, u8), List<u8>)>>(List::cons(((b'\x81', b'\xA9'), identity::<List<u8>>(crate::Bytes::List::literal(b"2069"))), identity::<List<((u8, u8), List<u8>)>>(List::nil())))))))))))))))))))
}

pub fn escaped_char (bytes: bool, quote: u8, c: u8) -> List<u8> {
    let esc = b'\\';
    let n = nat_of_char(c.clone());
    let hex = identity::<List<u8>>(crate::Bytes::List::literal(b"0123456789abcdef"));
    if c.clone() == quote.clone() || c.clone() == esc.clone() {
        identity::<List<u8>>(crate::Bytes::List::cons(esc.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::cons(c.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::nil())))))
    } else {
        if n.clone() == crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10])) {
            identity::<List<u8>>(crate::Bytes::List::cons(esc.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::literal(b"n"))))
        } else {
            if n.clone() == crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[13])) {
                identity::<List<u8>>(crate::Bytes::List::cons(esc.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::literal(b"r"))))
            } else {
                if n.clone() == crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[9])) {
                    identity::<List<u8>>(crate::Bytes::List::cons(esc.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::literal(b"t"))))
                } else {
                    if n.clone() == num_bigint::BigInt::ZERO {
                        identity::<List<u8>>(crate::Bytes::List::cons(esc.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::literal(b"0"))))
                    } else {
                        if n.clone() < crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[32])) || (n.clone() == crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[127])) || bytes.clone() && crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[128])) <= n.clone()) {
                            identity::<List<u8>>(crate::Bytes::List::cons(esc.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::cons(b'x', ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::cons(crate::List::nth(hex.clone(), crate::Rust_Numbers::unsigned(n.clone(), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[16]))).0), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::cons(crate::List::nth(hex.clone(), crate::Rust_Numbers::unsigned(n.clone(), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[16]))).1), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::nil())))))))))
                        } else {
                            identity::<List<u8>>(crate::Bytes::List::cons(c.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::nil())))
                        }
                    }
                }
            }
        }
    }
}

pub fn escaped_string_content (xa: List<u8>) -> List<u8> {
    match crate::Bytes::uncons(xa.clone()) {
        Option::None => maps(
            Rc::new(move |a: u8| -> List<u8> {
                escaped_char(false, b'"', a.clone())
            }) as Rc<dyn Fn(u8) -> List<u8>>,
            identity::<List<u8>>(List::nil())
        ),
        Option::Some ((y, ys)) => match crate::Bytes::uncons(ys.clone()) {
            Option::None => maps(
                Rc::new(move |a: u8| -> List<u8> {
                    escaped_char(false, b'"', a.clone())
                }) as Rc<dyn Fn(u8) -> List<u8>>,
                identity::<List<u8>>(crate::Bytes::List::cons(y.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::nil())))
            ),
            Option::Some ((ya, ysa)) => match crate::Bytes::uncons(ysa.clone()) {
                Option::None => maps(
                    Rc::new(move |a: u8| -> List<u8> {
                        escaped_char(false, b'"', a.clone())
                    }) as Rc<dyn Fn(u8) -> List<u8>>,
                    identity::<List<u8>>(crate::Bytes::List::cons(y.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::cons(ya.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::nil())))))
                ),
                Option::Some ((yb, ysb)) => match if y.clone() == b'\xE2' {
                    map_of(text_direction_escapes(), (ya.clone(), yb.clone()))
                } else {
                    Option::<List<u8>>::None
                } {
                    Option::None => append(escaped_char(false, b'"', y.clone()), escaped_string_content(identity::<List<u8>>(crate::Bytes::List::cons(ya.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::cons(yb.clone(), ysb.clone())))))),
                    Option::Some (digits) => identity::<List<u8>>(crate::Bytes::List::cons(b'\\', crate::List::append(::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::literal(b"u{")), crate::List::append(digits.clone(), crate::List::append(::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::literal(b"}")), escaped_string_content(ysb.clone())))))),
                    _ => panic!("non-exhaustive match"),
                },
                _ => panic!("non-exhaustive match"),
            },
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn quoted_string (bs: List<u8>) -> List<u8> {
    identity::<List<u8>>(crate::Bytes::List::cons(b'"', crate::List::append(escaped_string_content(crate::parser::source_chars(bs.clone())), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::literal(b"\"")))))
}

pub fn quoted_bytes (bytes: bool, q: u8, bs: List<u8>) -> List<u8> {
    identity::<List<u8>>(
        crate::Bytes::List::cons(q.clone(), crate::List::append(
            crate::List::maps(
                {
                    let q_cap = q.clone();
                    let bytes_cap = bytes.clone();
                    ::std::rc::Rc::new(move |a: u8| -> crate::Bytes::List<u8> {
                        escaped_char(bytes_cap.clone(), q_cap.clone(), a.clone())
                    }) as ::std::rc::Rc<dyn Fn(u8) -> crate::Bytes::List<u8>>
                },
                crate::parser::source_chars(bs.clone())
            ),
            ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::cons(q.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::nil())))
        ))
    )
}

pub fn integer_text (i: num_bigint::BigInt) -> List<u8> {
    append(
        if less_int(i.clone(), zero_int()) {
            identity::<List<u8>>(crate::Bytes::List::literal(b"-"))
        } else {
            identity::<List<u8>>(List::nil())
        },
        decimal_text(nat(abs_int(i.clone())))
    )
}

pub fn literal_text (x0: Lit) -> List<u8> {
    match x0 {
        Lit::LUnit => identity::<List<u8>>(crate::Bytes::List::literal(b"()")),
        Lit::LBool (b) => if b.clone() {
            identity::<List<u8>>(crate::Bytes::List::literal(b"true"))
        } else {
            identity::<List<u8>>(crate::Bytes::List::literal(b"false"))
        },
        Lit::LInt (n, t) => append(
            integer_text(n.clone()),
            optional_text(
                identity::<List<u8>>(List::nil()),
                Rc::new(move |a: IntTy| -> List<u8> {
                    integer_type_text(a.clone())
                }) as Rc<dyn Fn(IntTy) -> List<u8>>,
                t.clone()
            )
        ),
        Lit::LChar (n) => if n.clone() < crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[128])) {
            quoted_bytes(false, b'\'', identity::<List<u8>>(List::cons(crate::Arith::char_of_nat(n.clone()), identity::<List<u8>>(List::nil()))))
        } else {
            append(
                identity::<List<u8>>(crate::Bytes::List::literal(b"'\\")),
                append(
                    identity::<List<u8>>(crate::Bytes::List::literal(b"u{")),
                    append(
                        {
                            let hex = identity::<List<u8>>(crate::Bytes::List::literal(b"0123456789abcdef"));
                            snd(
                                identity::<(List<u8>, List<u8>)>(
                                    crate::Bytes::byte_span(
                                        Rc::new(move |a: u8| -> bool {
                                            b'0' == a.clone()
                                        }) as Rc<dyn Fn(u8) -> bool>,
                                        mapa(
                                            {
                                                let n_cap = n.clone();
                                                let hex_cap = hex.clone();
                                                Rc::new(move |i: num_bigint::BigInt| -> u8 {
                                                    nth(hex_cap.clone(), crate::Rust_Numbers::unsigned(crate::Rust_Numbers::unsigned(n_cap.clone(), crate::Arith::power(crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[16])), i.clone())).0, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[16]))).1)
                                                }) as Rc<dyn Fn(num_bigint::BigInt) -> u8>
                                            },
                                            identity::<List<num_bigint::BigInt>>(List::cons(crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[5])), identity::<List<num_bigint::BigInt>>(List::cons(crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4])), identity::<List<num_bigint::BigInt>>(List::cons(crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[3])), identity::<List<num_bigint::BigInt>>(List::cons(crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2])), identity::<List<num_bigint::BigInt>>(List::cons(num_bigint::BigInt::from(1u8), identity::<List<num_bigint::BigInt>>(List::cons(num_bigint::BigInt::ZERO, identity::<List<num_bigint::BigInt>>(List::nil())))))))))))))
                                        )
                                    )
                                )
                            )
                        },
                        identity::<List<u8>>(crate::Bytes::List::literal(b"}'"))
                    )
                )
            )
        },
        Lit::LByte (b) => identity::<List<u8>>(crate::Bytes::List::cons(b'b', quoted_bytes(true, b'\'', ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::cons(b.clone(), ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::nil())))))),
        Lit::LStr (bs) => quoted_string(bs.clone()),
        Lit::LByteStr (bs) => identity::<List<u8>>(crate::Bytes::List::cons(b'b', quoted_bytes(true, b'"', bs.clone()))),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn ident_text (tab: Symtab, x1: Ident) -> List<u8> {
    match (tab, x1) {
        (taba, Ident::Raw (s)) => name_text(taba.clone(), s.clone()),
        (taba, Ident::Local (s, _)) => name_text(taba.clone(), s.clone()),
        (taba, Ident::Global (s, _)) => name_text(taba.clone(), s.clone()),
        (_, Ident::Gen (n)) => append(identity::<List<u8>>(crate::Bytes::List::literal(b"__rustlight_gen_")), decimal_text(num_bigint::BigInt::from(n.clone()))),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn pattern_text_in (tab: Symtab, nested: bool, x2: Pat) -> List<u8> {
    match (tab, nested, x2) {
        (_, _, Pat::PWild) => identity::<List<u8>>(crate::Bytes::List::literal(b"_")),
        (taba, _, Pat::PRawIdent (n)) => name_text(taba.clone(), n.clone()),
        (taba, _, Pat::PVar (m, x)) => append(mut_text(m.clone()), ident_text(taba.clone(), x.clone())),
        (taba, _, Pat::PAt (m, x, p0)) => {
            let p = *p0;
            append(mut_text(m.clone()), append(ident_text(taba.clone(), x.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b" @ ")), parens(pattern_text_in(taba.clone(), false, p.clone())))))
        },
        (_, _, Pat::PLit (l)) => literal_text(l.clone()),
        (taba, _, Pat::PRef (m, p0)) => {
            let p = *p0;
            append(identity::<List<u8>>(crate::Bytes::List::literal(b"&")), append(mut_text(m.clone()), parens(pattern_text_in(taba.clone(), false, p.clone()))))
        },
        (taba, _, Pat::PTuple (p0)) => {
            let ps = *p0;
            tuple_text(
                mapa(
                    {
                        let taba_cap = taba.clone();
                        Rc::new(move |a: Pat| -> List<u8> {
                            pattern_text_in(taba_cap.clone(), false, a.clone())
                        }) as Rc<dyn Fn(Pat) -> List<u8>>
                    },
                    ps.clone()
                )
            )
        },
        (taba, _, Pat::PAssocUnit (p, ts, n)) => assoc_path_text(taba.clone(), p.clone(), ts.clone(), n.clone()),
        (taba, _, Pat::PCtor (p, p0)) => {
            let ps = *p0;
            append(
                path_text(taba.clone(), written_path(p.clone())),
                match map_option(
                    {
                        let taba_cap = taba.clone();
                        Rc::new(move |a: List<Pat>| -> List<List<u8>> {
                            mapa(
                                {
                                    let taba_cap_cap = taba_cap.clone();
                                    Rc::new(move |aa: Pat| -> List<u8> {
                                        pattern_text_in(taba_cap_cap.clone(), false, aa.clone())
                                    }) as Rc<dyn Fn(Pat) -> List<u8>>
                                },
                                a.clone()
                            )
                        }) as Rc<dyn Fn(List<Pat>) -> List<List<u8>>>
                    },
                    ps.clone()
                ) {
                    Option::None => identity::<List<u8>>(List::nil()),
                    Option::Some (a) => (*comp(
                        Rc::new(move |aa: List<u8>| -> List<u8> {
                            parens(aa.clone())
                        }) as Rc<dyn Fn(List<u8>) -> List<u8>>,
                        Rc::new(move |aa: List<List<u8>>| -> List<u8> {
                            comma_join(aa.clone())
                        }) as Rc<dyn Fn(List<List<u8>>) -> List<u8>>
                    ))(a.clone()),
                    _ => panic!("non-exhaustive match"),
                }
            )
        },
        (taba, _, Pat::PStruct (p, p0, rest)) => {
            let fs = *p0;
            append(
                path_text(taba.clone(), written_path(p.clone())),
                append(
                    identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
                    braces(
                        comma_join(
                            append(
                                mapa(
                                    {
                                        let taba_cap = taba.clone();
                                        Rc::new(move |a: (u64, List<u8>)| -> List<u8> {
                                            match a.clone() {
                                                (n, s) => append(name_text(taba_cap.clone(), n.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b": ")), s.clone())),
                                                _ => panic!("non-exhaustive match"),
                                            }
                                        }) as Rc<dyn Fn((u64, List<u8>)) -> List<u8>>
                                    },
                                    mapa(
                                        {
                                            let taba_cap = taba.clone();
                                            Rc::new(move |a: (u64, Pat)| -> (u64, List<u8>) {
                                                map_prod(
                                                    Rc::new(move |aa: u64| -> u64 {
                                                        id(aa.clone())
                                                    }) as Rc<dyn Fn(u64) -> u64>,
                                                    {
                                                        let taba_cap_cap = taba_cap.clone();
                                                        Rc::new(move |aa: Pat| -> List<u8> {
                                                            pattern_text_in(taba_cap_cap.clone(), false, aa.clone())
                                                        }) as Rc<dyn Fn(Pat) -> List<u8>>
                                                    },
                                                    a.clone()
                                                )
                                            }) as Rc<dyn Fn((u64, Pat)) -> (u64, List<u8>)>
                                        },
                                        fs.clone()
                                    )
                                ),
                                if rest.clone() {
                                    identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(crate::Bytes::List::literal(b"..")), identity::<List<List<u8>>>(List::nil())))
                                } else {
                                    identity::<List<List<u8>>>(List::nil())
                                }
                            )
                        )
                    )
                )
            )
        },
        (taba, nesteda, Pat::POr (p0)) => {
            let ps = *p0;
            {
                let alternatives = text_join(
                    identity::<List<u8>>(crate::Bytes::List::literal(b" | ")),
                    mapa(
                        {
                            let taba_cap = taba.clone();
                            Rc::new(move |a: Pat| -> List<u8> {
                                pattern_text_in(taba_cap.clone(), true, a.clone())
                            }) as Rc<dyn Fn(Pat) -> List<u8>>
                        },
                        ps.clone()
                    )
                );
                if nesteda.clone() {
                    parens(alternatives.clone())
                } else {
                    alternatives.clone()
                }
            }
        },
        (_, _, Pat::PRange (lo, kind, hi)) => append(
            optional_text(
                identity::<List<u8>>(List::nil()),
                Rc::new(move |a: Lit| -> List<u8> {
                    literal_text(a.clone())
                }) as Rc<dyn Fn(Lit) -> List<u8>>,
                lo.clone()
            ),
            append(
                match kind.clone() {
                    RangeK::HalfOpen => identity::<List<u8>>(crate::Bytes::List::literal(b"..")),
                    RangeK::Closed => identity::<List<u8>>(crate::Bytes::List::literal(b"..=")),
                    _ => panic!("non-exhaustive match"),
                },
                optional_text(
                    identity::<List<u8>>(List::nil()),
                    Rc::new(move |a: Lit| -> List<u8> {
                        literal_text(a.clone())
                    }) as Rc<dyn Fn(Lit) -> List<u8>>,
                    hi.clone()
                )
            )
        ),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn pattern_text (tab: Symtab, p: Pat) -> List<u8> {
    pattern_text_in(tab.clone(), false, p.clone())
}

pub fn if_clause_text (tab: Symtab, clause: (Option<Pat>, List<u8>)) -> List<u8> {
    match clause.clone() {
        (p, s) => append(
            match p.clone() {
                Option::None => identity::<List<u8>>(List::nil()),
                Option::Some (pa) => append(identity::<List<u8>>(crate::Bytes::List::literal(b"let ")), append(pattern_text(tab.clone(), pa.clone()), identity::<List<u8>>(crate::Bytes::List::literal(b" = ")))),
                _ => panic!("non-exhaustive match"),
            },
            parens(s.clone())
        ),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn parenthesize (context_prec: num_bigint::BigInt, prec: num_bigint::BigInt, s: List<u8>) -> List<u8> {
    if prec.clone() < context_prec.clone() {
        parens(s.clone())
    } else {
        s.clone()
    }
}

pub fn ends_in_cast (x0: Expr) -> bool {
    match x0 {
        Expr::Expr (p0, p0a) => match *p0 {
            Ekind::ECast (p0b, p0c) => true,
            Ekind::EBinOp (p0b, p0c, p0d) => {
                let r = *p0d;
                ends_in_cast(r.clone())
            },
            Ekind::ELit (p0b) => false,
            Ekind::EVar (p0b) => false,
            Ekind::EPath (p0b, p0c) => false,
            Ekind::EAssocPath (p0b, p0c, p0d) => false,
            Ekind::ETuple (p0b) => false,
            Ekind::EArray (p0b) => false,
            Ekind::ECtor (p0b, p0c, p0d) => false,
            Ekind::EStruct (p0b, p0c, p0d) => false,
            Ekind::EField (p0b, p0c) => false,
            Ekind::EIndex (p0b, p0c) => false,
            Ekind::EUnOp (p0b, p0c) => false,
            Ekind::EBorrow (p0b, p0c) => false,
            Ekind::ECall (p0b, p0c, p0d) => false,
            Ekind::EMethod (p0b, p0c, p0d, p0e, p0f) => false,
            Ekind::ETraitCall (p0b, p0c, p0d, p0e, p0f) => false,
            Ekind::EIdentity (p0b, p0c, p0d) => false,
            Ekind::EBoxNew (p0b, p0c) => false,
            Ekind::ERcNew (p0b, p0c) => false,
            Ekind::EPanic (p0b) => false,
            Ekind::EClosure (p0b, p0c, p0d, p0e) => false,
            Ekind::EBlock (p0b) => false,
            Ekind::EIf (p0b, p0c, p0d) => false,
            Ekind::EIfLet (p0b, p0c, p0d, p0e) => false,
            Ekind::EIfLetChain (p0b, p0c, p0d) => false,
            Ekind::EMatch (p0b, p0c) => false,
            Ekind::ELoop (p0b) => false,
            Ekind::EWhile (p0b, p0c) => false,
            Ekind::EAssign (p0b, p0c) => false,
            Ekind::EAssignOp (p0b, p0c, p0d) => false,
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn member_text (tab: Symtab, x1: Member) -> List<u8> {
    match (tab, x1) {
        (taba, Member::NamedField (n)) => name_text(taba.clone(), n.clone()),
        (_, Member::TupleIdx (n)) => decimal_text(num_bigint::BigInt::from(n.clone())),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn unary_text (x0: Uop) -> List<u8> {
    match x0 {
        Uop::OpNeg => identity::<List<u8>>(crate::Bytes::List::literal(b"-")),
        Uop::OpNot => identity::<List<u8>>(crate::Bytes::List::literal(b"!")),
        Uop::OpDeref => identity::<List<u8>>(crate::Bytes::List::literal(b"*")),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn macro_tree_text (x0: Lexeme) -> List<u8> {
    match x0 {
        Lexeme::Atom (_, s) => append(s.clone(), identity::<List<u8>>(crate::Bytes::List::literal(b" "))),
        Lexeme::Group (d, p0) => {
            let ts = *p0;
            append(
                match d.clone() {
                    Delim::Round => identity::<List<u8>>(crate::Bytes::List::literal(b"( ")),
                    Delim::Square => identity::<List<u8>>(crate::Bytes::List::literal(b"[ ")),
                    Delim::Curly => identity::<List<u8>>(crate::Bytes::List::literal(b"{ ")),
                    _ => panic!("non-exhaustive match"),
                },
                append(
                    maps(
                        Rc::new(move |a: Lexeme| -> List<u8> {
                            macro_tree_text(a.clone())
                        }) as Rc<dyn Fn(Lexeme) -> List<u8>>,
                        ts.clone()
                    ),
                    append(lx_close(d.clone()), identity::<List<u8>>(crate::Bytes::List::literal(b" ")))
                )
            )
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn macro_item_text (x0: MacroItem) -> List<u8> {
    match x0 {
        MacroItem::MacroRules (name, lhs, rhs) => append(identity::<List<u8>>(crate::Bytes::List::literal(b"macro_rules ! ")), append(name.clone(), append(identity::<List<u8>>(crate::Bytes::List::literal(b" { ")), append(macro_tree_text(Lexeme::Group (Delim::Round, Box::new(lhs.clone()))), append(identity::<List<u8>>(crate::Bytes::List::literal(b"=> ")), append(macro_tree_text(Lexeme::Group (Delim::Curly, Box::new(rhs.clone()))), identity::<List<u8>>(crate::Bytes::List::literal(b"}")))))))),
        MacroItem::MacroInvocation (name, args) => append(name.clone(), append(identity::<List<u8>>(crate::Bytes::List::literal(b" ! ")), append(macro_tree_text(Lexeme::Group (Delim::Round, Box::new(args.clone()))), identity::<List<u8>>(crate::Bytes::List::literal(b";"))))),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn bound_text (tab: Symtab, x1: Bound) -> List<u8> {
    match (tab, x1) {
        (taba, Bound::BTrait (p, ts)) => append(
            path_text(taba.clone(), p.clone()),
            angles(
                mapa(
                    {
                        let taba_cap = taba.clone();
                        Rc::new(move |a: Ty| -> List<u8> {
                            type_text(taba_cap.clone(), a.clone())
                        }) as Rc<dyn Fn(Ty) -> List<u8>>
                    },
                    ts.clone()
                )
            )
        ),
        (taba, Bound::BLifetime (l)) => lifetime_text(taba.clone(), l.clone()),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn bounds_text (tab: Symtab, bs: List<Bound>) -> List<u8> {
    text_join(
        identity::<List<u8>>(crate::Bytes::List::literal(b" + ")),
        mapa(
            {
                let tab_cap = tab.clone();
                Rc::new(move |a: Bound| -> List<u8> {
                    bound_text(tab_cap.clone(), a.clone())
                }) as Rc<dyn Fn(Bound) -> List<u8>>
            },
            bs.clone()
        )
    )
}

pub fn gparam_text (tab: Symtab, x1: Gparam) -> List<u8> {
    match (tab, x1) {
        (taba, Gparam::GPType (n, bs)) => append(
            name_text(taba.clone(), n.clone()),
            if null(bs.clone()) {
                identity::<List<u8>>(List::nil())
            } else {
                append(identity::<List<u8>>(crate::Bytes::List::literal(b": ")), bounds_text(taba.clone(), bs.clone()))
            }
        ),
        (taba, Gparam::GPLifetime (l)) => lifetime_text(taba.clone(), l.clone()),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn predicate_text (tab: Symtab, x1: Wpred) -> List<u8> {
    match (tab, x1) {
        (taba, Wpred::WType (t, bs)) => append(type_text(taba.clone(), t.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b": ")), bounds_text(taba.clone(), bs.clone()))),
        (taba, Wpred::WLifetime (l, ls)) => append(
            lifetime_text(taba.clone(), l.clone()),
            append(
                identity::<List<u8>>(crate::Bytes::List::literal(b": ")),
                text_join(
                    identity::<List<u8>>(crate::Bytes::List::literal(b" + ")),
                    mapa(
                        {
                            let taba_cap = taba.clone();
                            Rc::new(move |a: Lt| -> List<u8> {
                                lifetime_text(taba_cap.clone(), a.clone())
                            }) as Rc<dyn Fn(Lt) -> List<u8>>
                        },
                        ls.clone()
                    )
                )
            )
        ),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn where_text (tab: Symtab, ws: List<Wpred>) -> List<u8> {
    if null(ws.clone()) {
        identity::<List<u8>>(List::nil())
    } else {
        append(
            identity::<List<u8>>(crate::Bytes::List::literal(b" where ")),
            comma_join(
                mapa(
                    {
                        let tab_cap = tab.clone();
                        Rc::new(move |a: Wpred| -> List<u8> {
                            predicate_text(tab_cap.clone(), a.clone())
                        }) as Rc<dyn Fn(Wpred) -> List<u8>>
                    },
                    ws.clone()
                )
            )
        )
    }
}

pub fn signature_text (tab: Symtab, x1: FnSig) -> List<u8> {
    {
        let (taba, FnSig::FnSig (n, gs, args, ret, ws)) = (tab, x1);
        append(
            identity::<List<u8>>(crate::Bytes::List::literal(b"fn ")),
            append(
                name_text(taba.clone(), n.clone()),
                append(
                    angles(
                        mapa(
                            {
                                let taba_cap = taba.clone();
                                Rc::new(move |a: Gparam| -> List<u8> {
                                    gparam_text(taba_cap.clone(), a.clone())
                                }) as Rc<dyn Fn(Gparam) -> List<u8>>
                            },
                            gs.clone()
                        )
                    ),
                    append(
                        parens(
                            comma_join(
                                mapa(
                                    {
                                        let taba_cap = taba.clone();
                                        Rc::new(move |a: (Pat, Ty)| -> List<u8> {
                                            match a.clone() {
                                                (p, t) => append(pattern_text_in(taba_cap.clone(), true, p.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b": ")), type_text(taba_cap.clone(), t.clone()))),
                                                _ => panic!("non-exhaustive match"),
                                            }
                                        }) as Rc<dyn Fn((Pat, Ty)) -> List<u8>>
                                    },
                                    args.clone()
                                )
                            )
                        ),
                        append(
                            optional_text(
                                identity::<List<u8>>(crate::Bytes::List::literal(b" -> ")),
                                {
                                    let taba_cap = taba.clone();
                                    Rc::new(move |a: Ty| -> List<u8> {
                                        type_text(taba_cap.clone(), a.clone())
                                    }) as Rc<dyn Fn(Ty) -> List<u8>>
                                },
                                ret.clone()
                            ),
                            where_text(taba.clone(), ws.clone())
                        )
                    )
                )
            )
        )
    }
}

pub fn derive_text (x0: Derive) -> List<u8> {
    match x0 {
        Derive::DClone => identity::<List<u8>>(crate::Bytes::List::literal(b"Clone")),
        Derive::DCopy => identity::<List<u8>>(crate::Bytes::List::literal(b"Copy")),
        Derive::DPartialEq => identity::<List<u8>>(crate::Bytes::List::literal(b"PartialEq")),
        Derive::DEq => identity::<List<u8>>(crate::Bytes::List::literal(b"Eq")),
        Derive::DDebug => identity::<List<u8>>(crate::Bytes::List::literal(b"Debug")),
        Derive::DPartialOrd => identity::<List<u8>>(crate::Bytes::List::literal(b"PartialOrd")),
        Derive::DOrd => identity::<List<u8>>(crate::Bytes::List::literal(b"Ord")),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn lint_path_text (x0: LintPath) -> List<u8> {
    {
        let LintPath::LintPath (ps) = x0;
        text_join(identity::<List<u8>>(crate::Bytes::List::literal(b"::")), ps.clone())
    }
}

pub fn lint_text (x0: LintSettings) -> List<u8> {
    {
        let LintSettings::LintSettings (ps, reason) = x0;
        append(
            identity::<List<u8>>(crate::Bytes::List::literal(b"allow")),
            parens(
                comma_join(
                    append(
                        mapa(
                            Rc::new(move |a: LintPath| -> List<u8> {
                                lint_path_text(a.clone())
                            }) as Rc<dyn Fn(LintPath) -> List<u8>>,
                            ps.clone()
                        ),
                        match reason.clone() {
                            Option::None => identity::<List<List<u8>>>(List::nil()),
                            Option::Some (s) => identity::<List<List<u8>>>(List::cons(append(identity::<List<u8>>(crate::Bytes::List::literal(b"reason = ")), quoted_string(s.clone())), identity::<List<List<u8>>>(List::nil()))),
                            _ => panic!("non-exhaustive match"),
                        }
                    )
                )
            )
        )
    }
}

pub fn attr_text (x0: Attr) -> List<u8> {
    match x0 {
        Attr::Inline => append(identity::<List<u8>>(crate::Bytes::List::literal(b"#[inline]")), newline()),
        Attr::ReprTransparent => append(identity::<List<u8>>(crate::Bytes::List::literal(b"#[repr(transparent)]")), newline()),
        Attr::CfgTest => append(identity::<List<u8>>(crate::Bytes::List::literal(b"#[cfg(test)]")), newline()),
        Attr::TestAttr => append(identity::<List<u8>>(crate::Bytes::List::literal(b"#[test]")), newline()),
        Attr::Derive (ds) => append(
            identity::<List<u8>>(crate::Bytes::List::literal(b"#[derive")),
            append(
                parens(
                    comma_join(
                        mapa(
                            Rc::new(move |a: Derive| -> List<u8> {
                                derive_text(a.clone())
                            }) as Rc<dyn Fn(Derive) -> List<u8>>,
                            ds.clone()
                        )
                    )
                ),
                append(identity::<List<u8>>(crate::Bytes::List::literal(b"]")), newline())
            )
        ),
        Attr::Allow (spec) => append(identity::<List<u8>>(crate::Bytes::List::literal(b"#[")), append(lint_text(spec.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b"]")), newline()))),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn vis_text (x0: Vis) -> List<u8> {
    match x0 {
        Vis::Priv => identity::<List<u8>>(List::nil()),
        Vis::Pub => identity::<List<u8>>(crate::Bytes::List::literal(b"pub ")),
        Vis::PubCrate => identity::<List<u8>>(crate::Bytes::List::literal(b"pub(crate) ")),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn else_text (alt: Option<Expr>, printed: Option<List<u8>>) -> List<u8> {
    match printed.clone() {
        Option::None => identity::<List<u8>>(List::nil()),
        Option::Some (s) => append(
            identity::<List<u8>>(crate::Bytes::List::literal(b" else ")),
            match alt.clone() {
                Option::None => braces(s.clone()),
                Option::Some (p0) => match p0 {
                    Expr::Expr (p0a, p0b) => match *p0a {
                        Ekind::ELit (p0c) => braces(s.clone()),
                        Ekind::EVar (p0c) => braces(s.clone()),
                        Ekind::EPath (p0c, p0d) => braces(s.clone()),
                        Ekind::EAssocPath (p0c, p0d, p0e) => braces(s.clone()),
                        Ekind::ETuple (p0c) => braces(s.clone()),
                        Ekind::EArray (p0c) => braces(s.clone()),
                        Ekind::ECtor (p0c, p0d, p0e) => braces(s.clone()),
                        Ekind::EStruct (p0c, p0d, p0e) => braces(s.clone()),
                        Ekind::EField (p0c, p0d) => braces(s.clone()),
                        Ekind::EIndex (p0c, p0d) => braces(s.clone()),
                        Ekind::EUnOp (p0c, p0d) => braces(s.clone()),
                        Ekind::EBinOp (p0c, p0d, p0e) => braces(s.clone()),
                        Ekind::ECast (p0c, p0d) => braces(s.clone()),
                        Ekind::EBorrow (p0c, p0d) => braces(s.clone()),
                        Ekind::ECall (p0c, p0d, p0e) => braces(s.clone()),
                        Ekind::EMethod (p0c, p0d, p0e, p0f, p0g) => braces(s.clone()),
                        Ekind::ETraitCall (p0c, p0d, p0e, p0f, p0g) => braces(s.clone()),
                        Ekind::EIdentity (p0c, p0d, p0e) => braces(s.clone()),
                        Ekind::EBoxNew (p0c, p0d) => braces(s.clone()),
                        Ekind::ERcNew (p0c, p0d) => braces(s.clone()),
                        Ekind::EPanic (p0c) => braces(s.clone()),
                        Ekind::EClosure (p0c, p0d, p0e, p0f) => braces(s.clone()),
                        Ekind::EBlock (p0c) => s.clone(),
                        Ekind::EIf (p0c, p0d, p0e) => s.clone(),
                        Ekind::EIfLet (p0c, p0d, p0e, p0f) => s.clone(),
                        Ekind::EIfLetChain (p0c, p0d, p0e) => s.clone(),
                        Ekind::EMatch (p0c, p0d) => braces(s.clone()),
                        Ekind::ELoop (p0c) => braces(s.clone()),
                        Ekind::EWhile (p0c, p0d) => braces(s.clone()),
                        Ekind::EAssign (p0c, p0d) => braces(s.clone()),
                        Ekind::EAssignOp (p0c, p0d, p0e) => braces(s.clone()),
                        _ => panic!("non-exhaustive match"),
                    },
                    _ => panic!("non-exhaustive match"),
                },
                _ => panic!("non-exhaustive match"),
            }
        ),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn function_text (tab: Symtab, x1: FnDecl) -> List<u8> {
    match (tab, x1) {
        (taba, FnDecl::FnDecl (attrs, v, siga, p0)) => {
            let b = *p0;
            append(
                maps(
                    Rc::new(move |a: Attr| -> List<u8> {
                        attr_text(a.clone())
                    }) as Rc<dyn Fn(Attr) -> List<u8>>,
                    attrs.clone()
                ),
                append(vis_text(v.clone()), append(signature_text(taba.clone(), siga.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b" ")), block_text(taba.clone(), b.clone()))))
            )
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn block_text (tab: Symtab, x1: Blk) -> List<u8> {
    match (tab, x1) {
        (taba, Blk::Body (p0, p0a)) => {
            let ss = *p0;
            let tail = *p0a;
            braces(
                text_join(
                    identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
                    append(
                        mapa(
                            {
                                let taba_cap = taba.clone();
                                Rc::new(move |a: Stmt| -> List<u8> {
                                    statement_text(taba_cap.clone(), a.clone())
                                }) as Rc<dyn Fn(Stmt) -> List<u8>>
                            },
                            ss.clone()
                        ),
                        match map_option(
                            {
                                let taba_cap = taba.clone();
                                Rc::new(move |a: Expr| -> List<u8> {
                                    expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                                }) as Rc<dyn Fn(Expr) -> List<u8>>
                            },
                            tail.clone()
                        ) {
                            Option::None => identity::<List<List<u8>>>(List::nil()),
                            Option::Some (x) => identity::<List<List<u8>>>(List::cons(x.clone(), identity::<List<List<u8>>>(List::nil()))),
                            _ => panic!("non-exhaustive match"),
                        }
                    )
                )
            )
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn statement_text (tab: Symtab, x1: Stmt) -> List<u8> {
    match (tab, x1) {
        (taba, Stmt::SLet (p, t, p0)) => {
            let init = *p0;
            append(
                identity::<List<u8>>(crate::Bytes::List::literal(b"let ")),
                append(
                    pattern_text_in(taba.clone(), true, p.clone()),
                    append(
                        optional_text(
                            identity::<List<u8>>(crate::Bytes::List::literal(b": ")),
                            {
                                let taba_cap = taba.clone();
                                Rc::new(move |a: Ty| -> List<u8> {
                                    type_text(taba_cap.clone(), a.clone())
                                }) as Rc<dyn Fn(Ty) -> List<u8>>
                            },
                            t.clone()
                        ),
                        append(
                            match map_option(
                                {
                                    let taba_cap = taba.clone();
                                    Rc::new(move |a: Expr| -> List<u8> {
                                        expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                                    }) as Rc<dyn Fn(Expr) -> List<u8>>
                                },
                                init.clone()
                            ) {
                                Option::None => identity::<List<u8>>(List::nil()),
                                Option::Some (a) => append(identity::<List<u8>>(crate::Bytes::List::literal(b" = ")), a.clone()),
                                _ => panic!("non-exhaustive match"),
                            },
                            identity::<List<u8>>(crate::Bytes::List::literal(b";"))
                        )
                    )
                )
            )
        },
        (taba, Stmt::SExpr (p0, semi)) => {
            let e = *p0;
            append(
                expression_text(taba.clone(), num_bigint::BigInt::ZERO, e.clone()),
                if semi.clone() {
                    identity::<List<u8>>(crate::Bytes::List::literal(b";"))
                } else {
                    identity::<List<u8>>(List::nil())
                }
            )
        },
        (taba, Stmt::SReturn (p0)) => {
            let e = *p0;
            append(
                identity::<List<u8>>(crate::Bytes::List::literal(b"return")),
                append(
                    match map_option(
                        {
                            let taba_cap = taba.clone();
                            Rc::new(move |a: Expr| -> List<u8> {
                                expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                            }) as Rc<dyn Fn(Expr) -> List<u8>>
                        },
                        e.clone()
                    ) {
                        Option::None => identity::<List<u8>>(List::nil()),
                        Option::Some (a) => append(identity::<List<u8>>(crate::Bytes::List::literal(b" ")), a.clone()),
                        _ => panic!("non-exhaustive match"),
                    },
                    identity::<List<u8>>(crate::Bytes::List::literal(b";"))
                )
            )
        },
        (_, Stmt::SBreak) => identity::<List<u8>>(crate::Bytes::List::literal(b"break;")),
        (_, Stmt::SContinue) => identity::<List<u8>>(crate::Bytes::List::literal(b"continue;")),
        (_, Stmt::SMacro (m)) => macro_item_text(m.clone()),
        (taba, Stmt::SLocalFn (p0)) => {
            let f = *p0;
            function_text(taba.clone(), f.clone())
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn expression_text (tab: Symtab, context_prec: num_bigint::BigInt, x2: Expr) -> List<u8> {
    match (tab, context_prec, x2) {
        (taba, context_preca, Expr::Expr (p0, _)) => {
            let k = *p0;
            expression_kind_text(taba.clone(), context_preca.clone(), k.clone())
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn expression_kind_text (tab: Symtab, context_prec: num_bigint::BigInt, x2: Ekind) -> List<u8> {
    match (tab, context_prec, x2) {
        (_, _, Ekind::ELit (l)) => literal_text(l.clone()),
        (taba, _, Ekind::EVar (x)) => ident_text(taba.clone(), x.clone()),
        (taba, _, Ekind::EPath (p, ts)) => append(path_text(taba.clone(), written_path(p.clone())), turbofish(taba.clone(), ts.clone())),
        (taba, _, Ekind::EAssocPath (p, ts, n)) => assoc_path_text(taba.clone(), p.clone(), ts.clone(), n.clone()),
        (taba, _, Ekind::ETuple (p0)) => {
            let es = *p0;
            tuple_text(
                mapa(
                    {
                        let taba_cap = taba.clone();
                        Rc::new(move |a: Expr| -> List<u8> {
                            expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                        }) as Rc<dyn Fn(Expr) -> List<u8>>
                    },
                    es.clone()
                )
            )
        },
        (taba, _, Ekind::EArray (p0)) => {
            let es = *p0;
            enclosure(
                identity::<List<u8>>(crate::Bytes::List::literal(b"[")),
                identity::<List<u8>>(crate::Bytes::List::literal(b"]")),
                comma_join(
                    mapa(
                        {
                            let taba_cap = taba.clone();
                            Rc::new(move |a: Expr| -> List<u8> {
                                expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                            }) as Rc<dyn Fn(Expr) -> List<u8>>
                        },
                        es.clone()
                    )
                )
            )
        },
        (taba, _, Ekind::ECtor (p, ts, p0)) => {
            let es = *p0;
            append(
                path_text(taba.clone(), written_path(p.clone())),
                append(
                    turbofish(taba.clone(), ts.clone()),
                    if null(es.clone()) {
                        identity::<List<u8>>(List::nil())
                    } else {
                        parens(
                            comma_join(
                                mapa(
                                    {
                                        let taba_cap = taba.clone();
                                        Rc::new(move |a: Expr| -> List<u8> {
                                            expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                                        }) as Rc<dyn Fn(Expr) -> List<u8>>
                                    },
                                    es.clone()
                                )
                            )
                        )
                    }
                )
            )
        },
        (taba, context_preca, Ekind::EStruct (p, ts, p0)) => {
            let fs = *p0;
            parenthesize(
                context_preca.clone(),
                num_bigint::BigInt::ZERO,
                append(
                    path_text(taba.clone(), written_path(p.clone())),
                    append(
                        turbofish(taba.clone(), ts.clone()),
                        append(
                            identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
                            braces(
                                comma_join(
                                    mapa(
                                        {
                                            let taba_cap = taba.clone();
                                            Rc::new(move |a: (u64, List<u8>)| -> List<u8> {
                                                match a.clone() {
                                                    (n, s) => append(name_text(taba_cap.clone(), n.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b": ")), s.clone())),
                                                    _ => panic!("non-exhaustive match"),
                                                }
                                            }) as Rc<dyn Fn((u64, List<u8>)) -> List<u8>>
                                        },
                                        mapa(
                                            {
                                                let taba_cap = taba.clone();
                                                Rc::new(move |a: (u64, Expr)| -> (u64, List<u8>) {
                                                    map_prod(
                                                        Rc::new(move |aa: u64| -> u64 {
                                                            id(aa.clone())
                                                        }) as Rc<dyn Fn(u64) -> u64>,
                                                        {
                                                            let taba_cap_cap = taba_cap.clone();
                                                            Rc::new(move |aa: Expr| -> List<u8> {
                                                                expression_text(taba_cap_cap.clone(), num_bigint::BigInt::ZERO, aa.clone())
                                                            }) as Rc<dyn Fn(Expr) -> List<u8>>
                                                        },
                                                        a.clone()
                                                    )
                                                }) as Rc<dyn Fn((u64, Expr)) -> (u64, List<u8>)>
                                            },
                                            fs.clone()
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        },
        (taba, context_preca, Ekind::EField (p0, f)) => {
            let e = *p0;
            parenthesize(context_preca.clone(), postfix_precedence(), append(expression_text(taba.clone(), postfix_precedence(), e.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b".")), member_text(taba.clone(), f.clone()))))
        },
        (taba, context_preca, Ekind::EIndex (p0, p0a)) => {
            let a = *p0;
            let i = *p0a;
            parenthesize(context_preca.clone(), postfix_precedence(), append(expression_text(taba.clone(), postfix_precedence(), a.clone()), enclosure(identity::<List<u8>>(crate::Bytes::List::literal(b"[")), identity::<List<u8>>(crate::Bytes::List::literal(b"]")), expression_text(taba.clone(), num_bigint::BigInt::ZERO, i.clone()))))
        },
        (taba, context_preca, Ekind::EUnOp (op, p0)) => {
            let e = *p0;
            parenthesize(context_preca.clone(), unary_precedence(), append(unary_text(op.clone()), expression_text(taba.clone(), unary_precedence(), e.clone())))
        },
        (taba, context_preca, Ekind::EBinOp (op, p0, p0a)) => {
            let l = *p0;
            let r = *p0a;
            match write_operator(op.clone()) {
                (token, p) => {
                    let protect_cast = (<crate::ast::Bop as crate::HOL::Equal>::equal(op.clone(), crate::ast::Bop::OpLt) || <crate::ast::Bop as crate::HOL::Equal>::equal(op.clone(), crate::ast::Bop::OpShl)) && ends_in_cast(l.clone());
                    {
                        let lhs = expression_text(
                            taba.clone(),
                            if protect_cast.clone() {
                                suc(cast_precedence())
                            } else {
                                if p.clone() == crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4])) {
                                    suc(p.clone())
                                } else {
                                    p.clone()
                                }
                            },
                            l.clone()
                        );
                        parenthesize(context_preca.clone(), p.clone(), append(lhs.clone(), append(identity::<List<u8>>(crate::Bytes::List::literal(b" ")), append(token.clone(), append(identity::<List<u8>>(crate::Bytes::List::literal(b" ")), expression_text(taba.clone(), suc(p.clone()), r.clone()))))))
                    }
                },
                _ => panic!("non-exhaustive match"),
            }
        },
        (taba, context_preca, Ekind::ECast (p0, t)) => {
            let e = *p0;
            parenthesize(context_preca.clone(), cast_precedence(), append(expression_text(taba.clone(), cast_precedence(), e.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b" as ")), type_text(taba.clone(), t.clone()))))
        },
        (taba, context_preca, Ekind::EBorrow (m, p0)) => {
            let e = *p0;
            parenthesize(context_preca.clone(), unary_precedence(), append(identity::<List<u8>>(crate::Bytes::List::literal(b"&")), append(mut_text(m.clone()), expression_text(taba.clone(), suc(unary_precedence()), e.clone()))))
        },
        (taba, context_preca, Ekind::ECall (p0, ts, p0a)) => {
            let e = *p0;
            let args = *p0a;
            parenthesize(
                context_preca.clone(),
                postfix_precedence(),
                append(
                    match e.clone() {
                        Expr::Expr (p0b, p0c) => match *p0b {
                            Ekind::ELit (p0d) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EVar (p0d) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EPath (p0d, p0e) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EAssocPath (p0d, p0e, p0f) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::ETuple (p0d) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EArray (p0d) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::ECtor (p0d, p0e, p0f) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EStruct (p0d, p0e, p0f) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EField (p0d, p0e) => match p0e {
                                Member::NamedField (p0f) => parens(expression_text(taba.clone(), num_bigint::BigInt::ZERO, e.clone())),
                                Member::TupleIdx (p0f) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                                _ => panic!("non-exhaustive match"),
                            },
                            Ekind::EIndex (p0d, p0e) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EUnOp (p0d, p0e) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EBinOp (p0d, p0e, p0f) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::ECast (p0d, p0e) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EBorrow (p0d, p0e) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::ECall (p0d, p0e, p0f) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EMethod (p0d, p0e, p0f, p0g, p0h) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::ETraitCall (p0d, p0e, p0f, p0g, p0h) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EIdentity (p0d, p0e, p0f) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EBoxNew (p0d, p0e) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::ERcNew (p0d, p0e) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EPanic (p0d) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EClosure (p0d, p0e, p0f, p0g) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EBlock (p0d) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EIf (p0d, p0e, p0f) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EIfLet (p0d, p0e, p0f, p0g) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EIfLetChain (p0d, p0e, p0f) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EMatch (p0d, p0e) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::ELoop (p0d) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EWhile (p0d, p0e) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EAssign (p0d, p0e) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            Ekind::EAssignOp (p0d, p0e, p0f) => expression_text(taba.clone(), postfix_precedence(), e.clone()),
                            _ => panic!("non-exhaustive match"),
                        },
                        _ => panic!("non-exhaustive match"),
                    },
                    append(
                        turbofish(taba.clone(), ts.clone()),
                        parens(
                            comma_join(
                                mapa(
                                    {
                                        let taba_cap = taba.clone();
                                        Rc::new(move |a: Expr| -> List<u8> {
                                            expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                                        }) as Rc<dyn Fn(Expr) -> List<u8>>
                                    },
                                    args.clone()
                                )
                            )
                        )
                    )
                )
            )
        },
        (taba, context_preca, Ekind::EMethod (p0, s, ts, p0a, _)) => {
            let e = *p0;
            let args = *p0a;
            parenthesize(
                context_preca.clone(),
                postfix_precedence(),
                append(
                    expression_text(taba.clone(), postfix_precedence(), e.clone()),
                    append(
                        identity::<List<u8>>(crate::Bytes::List::literal(b".")),
                        append(
                            name_text(taba.clone(), s.clone()),
                            append(
                                turbofish(taba.clone(), ts.clone()),
                                parens(
                                    comma_join(
                                        mapa(
                                            {
                                                let taba_cap = taba.clone();
                                                Rc::new(move |a: Expr| -> List<u8> {
                                                    expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                                                }) as Rc<dyn Fn(Expr) -> List<u8>>
                                            },
                                            args.clone()
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        },
        (taba, context_preca, Ekind::ETraitCall (tr, t, s, ts, p0)) => {
            let args = *p0;
            parenthesize(
                context_preca.clone(),
                postfix_precedence(),
                append(
                    enclosure(identity::<List<u8>>(crate::Bytes::List::literal(b"<")), identity::<List<u8>>(crate::Bytes::List::literal(b">")), append(type_text(taba.clone(), t.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b" as ")), path_text(taba.clone(), tr.clone())))),
                    append(
                        identity::<List<u8>>(crate::Bytes::List::literal(b"::")),
                        append(
                            name_text(taba.clone(), s.clone()),
                            append(
                                turbofish(taba.clone(), ts.clone()),
                                parens(
                                    comma_join(
                                        mapa(
                                            {
                                                let taba_cap = taba.clone();
                                                Rc::new(move |a: Expr| -> List<u8> {
                                                    expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                                                }) as Rc<dyn Fn(Expr) -> List<u8>>
                                            },
                                            args.clone()
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        },
        (taba, context_preca, Ekind::EIdentity (p, ts, p0)) => {
            let e = *p0;
            parenthesize(context_preca.clone(), postfix_precedence(), append(path_text(taba.clone(), p.clone()), append(turbofish(taba.clone(), ts.clone()), parens(expression_text(taba.clone(), num_bigint::BigInt::ZERO, e.clone())))))
        },
        (taba, _, Ekind::EBoxNew (p, p0)) => {
            let e = *p0;
            append(
                match p.clone() {
                    Option::None => identity::<List<u8>>(crate::Bytes::List::literal(b"::std::boxed::Box::new")),
                    Option::Some (a) => path_text(taba.clone(), a.clone()),
                    _ => panic!("non-exhaustive match"),
                },
                parens(expression_text(taba.clone(), num_bigint::BigInt::ZERO, e.clone()))
            )
        },
        (taba, _, Ekind::ERcNew (p, p0)) => {
            let e = *p0;
            append(
                match p.clone() {
                    Option::None => identity::<List<u8>>(crate::Bytes::List::literal(b"::std::rc::Rc::new")),
                    Option::Some (a) => path_text(taba.clone(), a.clone()),
                    _ => panic!("non-exhaustive match"),
                },
                parens(expression_text(taba.clone(), num_bigint::BigInt::ZERO, e.clone()))
            )
        },
        (_, _, Ekind::EPanic (msg)) => append(
            identity::<List<u8>>(crate::Bytes::List::literal(b"panic!")),
            parens(
                optional_text(
                    identity::<List<u8>>(List::nil()),
                    Rc::new(move |a: MacroStringLiteral| -> List<u8> {
                        (*comp(
                            Rc::new(move |aa: List<u8>| -> List<u8> {
                                source_chars(aa.clone())
                            }) as Rc<dyn Fn(List<u8>) -> List<u8>>,
                            Rc::new(move |aa: MacroStringLiteral| -> List<u8> {
                                macro_literal_spelling(aa.clone())
                            }) as Rc<dyn Fn(MacroStringLiteral) -> List<u8>>
                        ))(a.clone())
                    }) as Rc<dyn Fn(MacroStringLiteral) -> List<u8>>,
                    msg.clone()
                )
            )
        ),
        (taba, context_preca, Ekind::EClosure (moved, args, ret, p0)) => {
            let body = *p0;
            parenthesize(
                context_preca.clone(),
                num_bigint::BigInt::ZERO,
                append(
                    if moved.clone() {
                        identity::<List<u8>>(crate::Bytes::List::literal(b"move "))
                    } else {
                        identity::<List<u8>>(List::nil())
                    },
                    append(
                        identity::<List<u8>>(crate::Bytes::List::literal(b"|")),
                        append(
                            comma_join(
                                mapa(
                                    {
                                        let taba_cap = taba.clone();
                                        Rc::new(move |a: (Pat, Option<Ty>)| -> List<u8> {
                                            match a.clone() {
                                                (p, t) => append(
                                                    pattern_text_in(taba_cap.clone(), true, p.clone()),
                                                    optional_text(
                                                        identity::<List<u8>>(crate::Bytes::List::literal(b": ")),
                                                        {
                                                            let taba_cap_cap = taba_cap.clone();
                                                            Rc::new(move |aa: Ty| -> List<u8> {
                                                                type_text(taba_cap_cap.clone(), aa.clone())
                                                            }) as Rc<dyn Fn(Ty) -> List<u8>>
                                                        },
                                                        t.clone()
                                                    )
                                                ),
                                                _ => panic!("non-exhaustive match"),
                                            }
                                        }) as Rc<dyn Fn((Pat, Option<Ty>)) -> List<u8>>
                                    },
                                    args.clone()
                                )
                            ),
                            append(
                                identity::<List<u8>>(crate::Bytes::List::literal(b"|")),
                                append(
                                    optional_text(
                                        identity::<List<u8>>(crate::Bytes::List::literal(b" -> ")),
                                        {
                                            let taba_cap = taba.clone();
                                            Rc::new(move |a: Ty| -> List<u8> {
                                                type_text(taba_cap.clone(), a.clone())
                                            }) as Rc<dyn Fn(Ty) -> List<u8>>
                                        },
                                        ret.clone()
                                    ),
                                    append(identity::<List<u8>>(crate::Bytes::List::literal(b" ")), expression_text(taba.clone(), num_bigint::BigInt::ZERO, body.clone()))
                                )
                            )
                        )
                    )
                )
            )
        },
        (taba, context_preca, Ekind::EBlock (p0)) => {
            let b = *p0;
            parenthesize(context_preca.clone(), num_bigint::BigInt::ZERO, block_text(taba.clone(), b.clone()))
        },
        (taba, context_preca, Ekind::EIf (p0, p0a, p0b)) => {
            let c = *p0;
            let yes = *p0a;
            let alt = *p0b;
            parenthesize(
                context_preca.clone(),
                num_bigint::BigInt::ZERO,
                append(
                    identity::<List<u8>>(crate::Bytes::List::literal(b"if ")),
                    append(
                        parens(expression_text(taba.clone(), num_bigint::BigInt::ZERO, c.clone())),
                        append(
                            identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
                            append(
                                block_text(taba.clone(), yes.clone()),
                                else_text(
                                    alt.clone(),
                                    map_option(
                                        {
                                            let taba_cap = taba.clone();
                                            Rc::new(move |a: Expr| -> List<u8> {
                                                expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                                            }) as Rc<dyn Fn(Expr) -> List<u8>>
                                        },
                                        alt.clone()
                                    )
                                )
                            )
                        )
                    )
                )
            )
        },
        (taba, context_preca, Ekind::EIfLet (p, p0, p0a, p0b)) => {
            let e = *p0;
            let yes = *p0a;
            let alt = *p0b;
            parenthesize(
                context_preca.clone(),
                num_bigint::BigInt::ZERO,
                append(
                    identity::<List<u8>>(crate::Bytes::List::literal(b"if let ")),
                    append(
                        pattern_text(taba.clone(), p.clone()),
                        append(
                            identity::<List<u8>>(crate::Bytes::List::literal(b" = ")),
                            append(
                                parens(expression_text(taba.clone(), num_bigint::BigInt::ZERO, e.clone())),
                                append(
                                    identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
                                    append(
                                        block_text(taba.clone(), yes.clone()),
                                        else_text(
                                            alt.clone(),
                                            map_option(
                                                {
                                                    let taba_cap = taba.clone();
                                                    Rc::new(move |a: Expr| -> List<u8> {
                                                        expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                                                    }) as Rc<dyn Fn(Expr) -> List<u8>>
                                                },
                                                alt.clone()
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        },
        (taba, context_preca, Ekind::EIfLetChain (p0, p0a, p0b)) => {
            let cs = *p0;
            let yes = *p0a;
            let alt = *p0b;
            parenthesize(
                context_preca.clone(),
                num_bigint::BigInt::ZERO,
                append(
                    identity::<List<u8>>(crate::Bytes::List::literal(b"if ")),
                    append(
                        text_join(
                            identity::<List<u8>>(crate::Bytes::List::literal(b" && ")),
                            mapa(
                                {
                                    let taba_cap = taba.clone();
                                    Rc::new(move |a: (Option<Pat>, List<u8>)| -> List<u8> {
                                        if_clause_text(taba_cap.clone(), a.clone())
                                    }) as Rc<dyn Fn((Option<Pat>, List<u8>)) -> List<u8>>
                                },
                                mapa(
                                    {
                                        let taba_cap = taba.clone();
                                        Rc::new(move |a: (Option<Pat>, Expr)| -> (Option<Pat>, List<u8>) {
                                            map_prod(
                                                Rc::new(move |aa: Option<Pat>| -> Option<Pat> {
                                                    id(aa.clone())
                                                }) as Rc<dyn Fn(Option<Pat>) -> Option<Pat>>,
                                                {
                                                    let taba_cap_cap = taba_cap.clone();
                                                    Rc::new(move |aa: Expr| -> List<u8> {
                                                        expression_text(taba_cap_cap.clone(), num_bigint::BigInt::ZERO, aa.clone())
                                                    }) as Rc<dyn Fn(Expr) -> List<u8>>
                                                },
                                                a.clone()
                                            )
                                        }) as Rc<dyn Fn((Option<Pat>, Expr)) -> (Option<Pat>, List<u8>)>
                                    },
                                    cs.clone()
                                )
                            )
                        ),
                        append(
                            identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
                            append(
                                block_text(taba.clone(), yes.clone()),
                                else_text(
                                    alt.clone(),
                                    map_option(
                                        {
                                            let taba_cap = taba.clone();
                                            Rc::new(move |a: Expr| -> List<u8> {
                                                expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                                            }) as Rc<dyn Fn(Expr) -> List<u8>>
                                        },
                                        alt.clone()
                                    )
                                )
                            )
                        )
                    )
                )
            )
        },
        (taba, context_preca, Ekind::EMatch (p0, p0a)) => {
            let e = *p0;
            let arms = *p0a;
            parenthesize(
                context_preca.clone(),
                num_bigint::BigInt::ZERO,
                append(
                    identity::<List<u8>>(crate::Bytes::List::literal(b"match ")),
                    append(
                        parens(expression_text(taba.clone(), num_bigint::BigInt::ZERO, e.clone())),
                        append(
                            identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
                            braces(
                                comma_join(
                                    mapa(
                                        {
                                            let taba_cap = taba.clone();
                                            Rc::new(move |a: Arm| -> List<u8> {
                                                arm_text(taba_cap.clone(), a.clone())
                                            }) as Rc<dyn Fn(Arm) -> List<u8>>
                                        },
                                        arms.clone()
                                    )
                                )
                            )
                        )
                    )
                )
            )
        },
        (taba, context_preca, Ekind::ELoop (p0)) => {
            let b = *p0;
            parenthesize(context_preca.clone(), num_bigint::BigInt::ZERO, append(identity::<List<u8>>(crate::Bytes::List::literal(b"loop ")), block_text(taba.clone(), b.clone())))
        },
        (taba, context_preca, Ekind::EWhile (p0, p0a)) => {
            let c = *p0;
            let b = *p0a;
            parenthesize(context_preca.clone(), num_bigint::BigInt::ZERO, append(identity::<List<u8>>(crate::Bytes::List::literal(b"while ")), append(parens(expression_text(taba.clone(), num_bigint::BigInt::ZERO, c.clone())), append(identity::<List<u8>>(crate::Bytes::List::literal(b" ")), block_text(taba.clone(), b.clone())))))
        },
        (taba, context_preca, Ekind::EAssign (p0, p0a)) => {
            let l = *p0;
            let r = *p0a;
            parenthesize(context_preca.clone(), num_bigint::BigInt::from(1u8), append(expression_text(taba.clone(), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2])), l.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b" = ")), expression_text(taba.clone(), num_bigint::BigInt::from(1u8), r.clone()))))
        },
        (taba, context_preca, Ekind::EAssignOp (op, p0, p0a)) => {
            let l = *p0;
            let r = *p0a;
            parenthesize(context_preca.clone(), num_bigint::BigInt::from(1u8), append(expression_text(taba.clone(), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2])), l.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b" ")), append(fst(write_operator(op.clone())), append(identity::<List<u8>>(crate::Bytes::List::literal(b"= ")), expression_text(taba.clone(), num_bigint::BigInt::from(1u8), r.clone()))))))
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn arm_text (tab: Symtab, x1: Arm) -> List<u8> {
    match (tab, x1) {
        (taba, Arm::Arm (p, p0, p0a)) => {
            let g = *p0;
            let body = *p0a;
            append(
                pattern_text(taba.clone(), p.clone()),
                append(
                    match map_option(
                        {
                            let taba_cap = taba.clone();
                            Rc::new(move |a: Expr| -> List<u8> {
                                expression_text(taba_cap.clone(), num_bigint::BigInt::ZERO, a.clone())
                            }) as Rc<dyn Fn(Expr) -> List<u8>>
                        },
                        g.clone()
                    ) {
                        Option::None => identity::<List<u8>>(List::nil()),
                        Option::Some (a) => append(identity::<List<u8>>(crate::Bytes::List::literal(b" if ")), a.clone()),
                        _ => panic!("non-exhaustive match"),
                    },
                    append(identity::<List<u8>>(crate::Bytes::List::literal(b" => ")), expression_text(taba.clone(), num_bigint::BigInt::ZERO, body.clone()))
                )
            )
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn use_text (tab: Symtab, x1: UseTree) -> List<u8> {
    match (tab, x1) {
        (taba, UseTree::UName (n)) => name_text(taba.clone(), n.clone()),
        (taba, UseTree::URename (n, alias)) => append(name_text(taba.clone(), n.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b" as ")), name_text(taba.clone(), alias.clone()))),
        (_, UseTree::UGlob) => identity::<List<u8>>(crate::Bytes::List::literal(b"*")),
        (taba, UseTree::UPath (n, p0)) => {
            let next = *p0;
            append(name_text(taba.clone(), n.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b"::")), use_text(taba.clone(), next.clone())))
        },
        (taba, UseTree::UGroup (p0)) => {
            let xs = *p0;
            braces(
                comma_join(
                    mapa(
                        {
                            let taba_cap = taba.clone();
                            Rc::new(move |a: UseTree| -> List<u8> {
                                use_text(taba_cap.clone(), a.clone())
                            }) as Rc<dyn Fn(UseTree) -> List<u8>>
                        },
                        xs.clone()
                    )
                )
            )
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn fields_text (tab: Symtab, x1: Fields) -> List<u8> {
    match (tab, x1) {
        (_, Fields::FUnit) => identity::<List<u8>>(List::nil()),
        (taba, Fields::FTuple (fs)) => parens(
            comma_join(
                mapa(
                    {
                        let taba_cap = taba.clone();
                        Rc::new(move |a: (Vis, Ty)| -> List<u8> {
                            match a.clone() {
                                (v, t) => append(vis_text(v.clone()), type_text(taba_cap.clone(), t.clone())),
                                _ => panic!("non-exhaustive match"),
                            }
                        }) as Rc<dyn Fn((Vis, Ty)) -> List<u8>>
                    },
                    fs.clone()
                )
            )
        ),
        (taba, Fields::FNamed (fs)) => append(
            identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
            braces(
                comma_join(
                    mapa(
                        {
                            let taba_cap = taba.clone();
                            Rc::new(move |a: (Vis, (u64, Ty))| -> List<u8> {
                                match a.clone() {
                                    (v, (n, t)) => append(vis_text(v.clone()), append(name_text(taba_cap.clone(), n.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b": ")), type_text(taba_cap.clone(), t.clone())))),
                                    _ => panic!("non-exhaustive match"),
                                }
                            }) as Rc<dyn Fn((Vis, (u64, Ty))) -> List<u8>>
                        },
                        fs.clone()
                    )
                )
            )
        ),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn item_text (tab: Symtab, x1: Item) -> List<u8> {
    match (tab, x1) {
        (taba, Item::IFn (f)) => function_text(taba.clone(), f.clone()),
        (taba, Item::IStruct (attrs, v, n, gs, ws, fields)) => append(
            maps(
                Rc::new(move |a: Attr| -> List<u8> {
                    attr_text(a.clone())
                }) as Rc<dyn Fn(Attr) -> List<u8>>,
                attrs.clone()
            ),
            append(
                vis_text(v.clone()),
                append(
                    identity::<List<u8>>(crate::Bytes::List::literal(b"struct ")),
                    append(
                        name_text(taba.clone(), n.clone()),
                        append(
                            angles(
                                mapa(
                                    {
                                        let taba_cap = taba.clone();
                                        Rc::new(move |a: Gparam| -> List<u8> {
                                            gparam_text(taba_cap.clone(), a.clone())
                                        }) as Rc<dyn Fn(Gparam) -> List<u8>>
                                    },
                                    gs.clone()
                                )
                            ),
                            match fields.clone() {
                                Fields::FUnit => append(fields_text(taba.clone(), fields.clone()), append(where_text(taba.clone(), ws.clone()), identity::<List<u8>>(crate::Bytes::List::literal(b";")))),
                                Fields::FTuple (_) => append(fields_text(taba.clone(), fields.clone()), append(where_text(taba.clone(), ws.clone()), identity::<List<u8>>(crate::Bytes::List::literal(b";")))),
                                Fields::FNamed (_) => append(where_text(taba.clone(), ws.clone()), fields_text(taba.clone(), fields.clone())),
                                _ => panic!("non-exhaustive match"),
                            }
                        )
                    )
                )
            )
        ),
        (taba, Item::IEnum (attrs, v, n, gs, ws, variants)) => append(
            maps(
                Rc::new(move |a: Attr| -> List<u8> {
                    attr_text(a.clone())
                }) as Rc<dyn Fn(Attr) -> List<u8>>,
                attrs.clone()
            ),
            append(
                vis_text(v.clone()),
                append(
                    identity::<List<u8>>(crate::Bytes::List::literal(b"enum ")),
                    append(
                        name_text(taba.clone(), n.clone()),
                        append(
                            angles(
                                mapa(
                                    {
                                        let taba_cap = taba.clone();
                                        Rc::new(move |a: Gparam| -> List<u8> {
                                            gparam_text(taba_cap.clone(), a.clone())
                                        }) as Rc<dyn Fn(Gparam) -> List<u8>>
                                    },
                                    gs.clone()
                                )
                            ),
                            append(
                                where_text(taba.clone(), ws.clone()),
                                append(
                                    identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
                                    braces(
                                        comma_join(
                                            mapa(
                                                {
                                                    let taba_cap = taba.clone();
                                                    Rc::new(move |a: (u64, Fields)| -> List<u8> {
                                                        match a.clone() {
                                                            (na, fs) => append(name_text(taba_cap.clone(), na.clone()), fields_text(taba_cap.clone(), fs.clone())),
                                                            _ => panic!("non-exhaustive match"),
                                                        }
                                                    }) as Rc<dyn Fn((u64, Fields)) -> List<u8>>
                                                },
                                                variants.clone()
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        ),
        (taba, Item::ITrait (attrs, v, tr, gs, bounds, ws, sigs)) => append(
            maps(
                Rc::new(move |a: Attr| -> List<u8> {
                    attr_text(a.clone())
                }) as Rc<dyn Fn(Attr) -> List<u8>>,
                attrs.clone()
            ),
            append(
                vis_text(v.clone()),
                append(
                    identity::<List<u8>>(crate::Bytes::List::literal(b"trait ")),
                    append(
                        path_text(taba.clone(), tr.clone()),
                        append(
                            angles(
                                mapa(
                                    {
                                        let taba_cap = taba.clone();
                                        Rc::new(move |a: Gparam| -> List<u8> {
                                            gparam_text(taba_cap.clone(), a.clone())
                                        }) as Rc<dyn Fn(Gparam) -> List<u8>>
                                    },
                                    gs.clone()
                                )
                            ),
                            append(
                                if null(bounds.clone()) {
                                    identity::<List<u8>>(List::nil())
                                } else {
                                    append(identity::<List<u8>>(crate::Bytes::List::literal(b": ")), bounds_text(taba.clone(), bounds.clone()))
                                },
                                append(
                                    where_text(taba.clone(), ws.clone()),
                                    append(
                                        identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
                                        braces(
                                            text_join(
                                                identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
                                                mapa(
                                                    {
                                                        let taba_cap = taba.clone();
                                                        Rc::new(move |s: FnSig| -> List<u8> {
                                                            append(signature_text(taba_cap.clone(), s.clone()), identity::<List<u8>>(crate::Bytes::List::literal(b";")))
                                                        }) as Rc<dyn Fn(FnSig) -> List<u8>>
                                                    },
                                                    sigs.clone()
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        ),
        (taba, Item::IImpl (attrs, gs, tr, t, ws, p0)) => {
            let fns = *p0;
            append(
                maps(
                    Rc::new(move |a: Attr| -> List<u8> {
                        attr_text(a.clone())
                    }) as Rc<dyn Fn(Attr) -> List<u8>>,
                    attrs.clone()
                ),
                append(
                    identity::<List<u8>>(crate::Bytes::List::literal(b"impl")),
                    append(
                        angles(
                            mapa(
                                {
                                    let taba_cap = taba.clone();
                                    Rc::new(move |a: Gparam| -> List<u8> {
                                        gparam_text(taba_cap.clone(), a.clone())
                                    }) as Rc<dyn Fn(Gparam) -> List<u8>>
                                },
                                gs.clone()
                            )
                        ),
                        append(
                            identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
                            append(
                                match tr.clone() {
                                    Option::None => identity::<List<u8>>(List::nil()),
                                    Option::Some (p) => append(type_text(taba.clone(), p.clone()), identity::<List<u8>>(crate::Bytes::List::literal(b" for "))),
                                    _ => panic!("non-exhaustive match"),
                                },
                                append(
                                    type_text(taba.clone(), t.clone()),
                                    append(
                                        where_text(taba.clone(), ws.clone()),
                                        append(
                                            identity::<List<u8>>(crate::Bytes::List::literal(b" ")),
                                            braces(
                                                text_join(
                                                    newline(),
                                                    mapa(
                                                        {
                                                            let taba_cap = taba.clone();
                                                            Rc::new(move |a: Item| -> List<u8> {
                                                                item_text(taba_cap.clone(), a.clone())
                                                            }) as Rc<dyn Fn(Item) -> List<u8>>
                                                        },
                                                        fns.clone()
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        },
        (taba, Item::IAlias (v, n, gs, ws, t)) => append(
            vis_text(v.clone()),
            append(
                identity::<List<u8>>(crate::Bytes::List::literal(b"type ")),
                append(
                    name_text(taba.clone(), n.clone()),
                    append(
                        angles(
                            mapa(
                                {
                                    let taba_cap = taba.clone();
                                    Rc::new(move |a: Gparam| -> List<u8> {
                                        gparam_text(taba_cap.clone(), a.clone())
                                    }) as Rc<dyn Fn(Gparam) -> List<u8>>
                                },
                                gs.clone()
                            )
                        ),
                        append(where_text(taba.clone(), ws.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b" = ")), append(type_text(taba.clone(), t.clone()), identity::<List<u8>>(crate::Bytes::List::literal(b";")))))
                    )
                )
            )
        ),
        (taba, Item::IConst (v, n, t, e)) => append(vis_text(v.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b"const ")), append(name_text(taba.clone(), n.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b": ")), append(type_text(taba.clone(), t.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b" = ")), append(expression_text(taba.clone(), num_bigint::BigInt::ZERO, e.clone()), identity::<List<u8>>(crate::Bytes::List::literal(b";"))))))))),
        (_, Item::IMacro (m)) => macro_item_text(m.clone()),
        (taba, Item::IUse (v, tree)) => append(vis_text(v.clone()), append(identity::<List<u8>>(crate::Bytes::List::literal(b"use ")), append(use_text(taba.clone(), tree.clone()), identity::<List<u8>>(crate::Bytes::List::literal(b";"))))),
        (taba, Item::IMod (v, n, p0)) => {
            let xs = *p0;
            append(
                vis_text(v.clone()),
                append(
                    identity::<List<u8>>(crate::Bytes::List::literal(b"mod ")),
                    append(
                        name_text(taba.clone(), n.clone()),
                        match map_option(
                            {
                                let taba_cap = taba.clone();
                                Rc::new(move |a: List<Item>| -> List<List<u8>> {
                                    mapa(
                                        {
                                            let taba_cap_cap = taba_cap.clone();
                                            Rc::new(move |aa: Item| -> List<u8> {
                                                item_text(taba_cap_cap.clone(), aa.clone())
                                            }) as Rc<dyn Fn(Item) -> List<u8>>
                                        },
                                        a.clone()
                                    )
                                }) as Rc<dyn Fn(List<Item>) -> List<List<u8>>>
                            },
                            xs.clone()
                        ) {
                            Option::None => identity::<List<u8>>(crate::Bytes::List::literal(b";")),
                            Option::Some (items) => append(identity::<List<u8>>(crate::Bytes::List::literal(b" ")), braces(text_join(newline(), items.clone()))),
                            _ => panic!("non-exhaustive match"),
                        }
                    )
                )
            )
        },
        (taba, Item::IAttributed (attrs, p0)) => {
            let i = *p0;
            append(
                maps(
                    Rc::new(move |a: Attr| -> List<u8> {
                        attr_text(a.clone())
                    }) as Rc<dyn Fn(Attr) -> List<u8>>,
                    attrs.clone()
                ),
                item_text(taba.clone(), i.clone())
            )
        },
        (taba, Item::IModuleLints (lints, p0)) => {
            let xs = *p0;
            text_join(
                append(newline(), newline()),
                append(
                    mapa(
                        Rc::new(move |spec: LintSettings| -> List<u8> {
                            append(identity::<List<u8>>(crate::Bytes::List::literal(b"#![")), append(lint_text(spec.clone()), identity::<List<u8>>(crate::Bytes::List::literal(b"]"))))
                        }) as Rc<dyn Fn(LintSettings) -> List<u8>>,
                        lints.clone()
                    ),
                    mapa(
                        {
                            let taba_cap = taba.clone();
                            Rc::new(move |a: Item| -> List<u8> {
                                item_text(taba_cap.clone(), a.clone())
                            }) as Rc<dyn Fn(Item) -> List<u8>>
                        },
                        xs.clone()
                    )
                )
            )
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn print_module (tab: Symtab, x1: Module) -> List<u8> {
    {
        let (taba, Module::Module (_, xs)) = (tab, x1);
        source_bytes(
            append(
                text_join(
                    append(newline(), newline()),
                    mapa(
                        {
                            let taba_cap = taba.clone();
                            Rc::new(move |a: Item| -> List<u8> {
                                item_text(taba_cap.clone(), a.clone())
                            }) as Rc<dyn Fn(Item) -> List<u8>>
                        },
                        xs.clone()
                    )
                ),
                newline()
            )
        )
    }
}

pub fn print_crate (x0: Crate) -> List<(List<u64>, List<u8>)> {
    {
        let Crate::Crate (tab, modules) = x0;
        mapa(
            {
                let tab_cap = tab.clone();
                Rc::new(move |m: Module| -> (List<u64>, List<u8>) {
                    let Module::Module (p, _) = m.clone();
                    (p.clone(), print_module(tab_cap.clone(), m.clone()))
                }) as Rc<dyn Fn(Module) -> (List<u64>, List<u8>)>
            },
            modules.clone()
        )
    }
}

pub fn operators () -> List<(List<u8>, (Bop, num_bigint::BigInt))> {
    identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"||")), (Bop::OpOr, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"&&")), (Bop::OpAnd, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[3])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"==")), (Bop::OpEq, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"!=")), (Bop::OpNe, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"<")), (Bop::OpLt, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"<=")), (Bop::OpLe, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b">")), (Bop::OpGt, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b">=")), (Bop::OpGe, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"|")), (Bop::OpBitOr, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[5])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"^")), (Bop::OpBitXor, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[6])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"&")), (Bop::OpBitAnd, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[7])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"<<")), (Bop::OpShl, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[8])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b">>")), (Bop::OpShr, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[8])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"+")), (Bop::OpAdd, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[9])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"-")), (Bop::OpSub, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[9])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"*")), (Bop::OpMul, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"/")), (Bop::OpDiv, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::cons((identity::<List<u8>>(crate::Bytes::List::literal(b"%")), (Bop::OpRem, crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10])))), identity::<List<(List<u8>, (Bop, num_bigint::BigInt))>>(List::nil())))))))))))))))))))))))))))))))))))))
}

pub fn read_operator (s: List<u8>) -> Option<(Bop, num_bigint::BigInt)> {
    map_of(operators(), s.clone())
}

pub fn write_operator (x0: Bop) -> (List<u8>, num_bigint::BigInt) {
    match x0 {
        Bop::OpOr => (identity::<List<u8>>(crate::Bytes::List::literal(b"||")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2]))),
        Bop::OpAnd => (identity::<List<u8>>(crate::Bytes::List::literal(b"&&")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[3]))),
        Bop::OpEq => (identity::<List<u8>>(crate::Bytes::List::literal(b"==")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4]))),
        Bop::OpNe => (identity::<List<u8>>(crate::Bytes::List::literal(b"!=")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4]))),
        Bop::OpLt => (identity::<List<u8>>(crate::Bytes::List::literal(b"<")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4]))),
        Bop::OpLe => (identity::<List<u8>>(crate::Bytes::List::literal(b"<=")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4]))),
        Bop::OpGt => (identity::<List<u8>>(crate::Bytes::List::literal(b">")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4]))),
        Bop::OpGe => (identity::<List<u8>>(crate::Bytes::List::literal(b">=")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4]))),
        Bop::OpBitOr => (identity::<List<u8>>(crate::Bytes::List::literal(b"|")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[5]))),
        Bop::OpBitXor => (identity::<List<u8>>(crate::Bytes::List::literal(b"^")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[6]))),
        Bop::OpBitAnd => (identity::<List<u8>>(crate::Bytes::List::literal(b"&")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[7]))),
        Bop::OpShl => (identity::<List<u8>>(crate::Bytes::List::literal(b"<<")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[8]))),
        Bop::OpShr => (identity::<List<u8>>(crate::Bytes::List::literal(b">>")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[8]))),
        Bop::OpAdd => (identity::<List<u8>>(crate::Bytes::List::literal(b"+")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[9]))),
        Bop::OpSub => (identity::<List<u8>>(crate::Bytes::List::literal(b"-")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[9]))),
        Bop::OpMul => (identity::<List<u8>>(crate::Bytes::List::literal(b"*")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]))),
        Bop::OpDiv => (identity::<List<u8>>(crate::Bytes::List::literal(b"/")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]))),
        Bop::OpRem => (identity::<List<u8>>(crate::Bytes::List::literal(b"%")), crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]))),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn cast_precedence () -> num_bigint::BigInt {
    crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[11]))
}

pub fn block_expression (x0: Expr) -> bool {
    match x0 {
        Expr::Expr (p0, _) => {
            let k = *p0;
            match k.clone() {
                Ekind::ELit (_) => false,
                Ekind::EVar (_) => false,
                Ekind::EPath (_, _) => false,
                Ekind::EAssocPath (_, _, _) => false,
                Ekind::ETuple (_) => false,
                Ekind::EArray (_) => false,
                Ekind::ECtor (_, _, _) => false,
                Ekind::EStruct (_, _, _) => false,
                Ekind::EField (_, _) => false,
                Ekind::EIndex (_, _) => false,
                Ekind::EUnOp (_, _) => false,
                Ekind::EBinOp (_, _, _) => false,
                Ekind::ECast (_, _) => false,
                Ekind::EBorrow (_, _) => false,
                Ekind::ECall (_, _, _) => false,
                Ekind::EMethod (_, _, _, _, _) => false,
                Ekind::ETraitCall (_, _, _, _, _) => false,
                Ekind::EIdentity (_, _, _) => false,
                Ekind::EBoxNew (_, _) => false,
                Ekind::ERcNew (_, _) => false,
                Ekind::EPanic (_) => false,
                Ekind::EClosure (_, _, _, _) => false,
                Ekind::EBlock (_) => true,
                Ekind::EIf (_, _, _) => true,
                Ekind::EIfLet (_, _, _, _) => true,
                Ekind::EIfLetChain (_, _, _) => true,
                Ekind::EMatch (_, _) => true,
                Ekind::ELoop (_) => true,
                Ekind::EWhile (_, _) => true,
                Ekind::EAssign (_, _) => false,
                Ekind::EAssignOp (_, _, _) => false,
                _ => panic!("non-exhaustive match"),
            }
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn unary_precedence () -> num_bigint::BigInt {
    crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[12]))
}

pub fn postfix_precedence () -> num_bigint::BigInt {
    crate::Rust_Numbers::natural(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[13]))
}
