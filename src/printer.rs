use ::std::convert::identity;
use crate::Arith::Num;
use crate::Arith::One;
use crate::Arith::abs_int;
use crate::Arith::char_of_nat;
use crate::Arith::nat;
use crate::Arith::nat_of_char;
use crate::Arith::power;
use crate::Arith::suc;
use crate::Arith::zero_int;
use crate::Bytes::List;
use crate::Euclidean_Rings::divide_nat;
use crate::Euclidean_Rings::modulo_nat;
use crate::Fun::comp;
use crate::Fun::id;
use crate::HOL::Equal;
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
use crate::ast::ContainerKind;
use crate::ast::Crate;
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
use crate::ast::LintPath;
use crate::ast::LintSettings;
use crate::ast::Lit;
use crate::ast::Lt;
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
use crate::parser::source_bytes;
use crate::parser::source_chars;
use crate::util::equal_int_ty;
use crate::util::macro_literal_spelling;
use crate::util::spelling;
use crate::util::written_path;
use num_bigint::*;

use num_traits::sign::Signed as _;
use std::marker::PhantomData;
use std::rc::Rc;
pub fn text_join(x1ba: List<u8>, xa: List<List<u8>>) -> List<u8> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(List<u8>, List<List<u8>>)>::None => identity::<List<u8>>(List::nil()),
        Option::Some((y, ys)) => {
            if (null(ys.clone())) {
                y.clone()
            } else {
                append(
                    y.clone(),
                    append(x1ba.clone(), text_join(x1ba.clone(), ys.clone())),
                )
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn comma_join(x: List<List<u8>>) -> List<u8> {
    text_join(identity::<List<u8>>(List::literal(b", ")), x.clone())
}

pub fn enclosure(left: List<u8>, right: List<u8>, text: List<u8>) -> List<u8> {
    append(left.clone(), append(text.clone(), right.clone()))
}

pub fn angles(xs: List<List<u8>>) -> List<u8> {
    if (null(xs.clone())) {
        identity::<List<u8>>(List::nil())
    } else {
        enclosure(
            identity::<List<u8>>(List::literal(b"<")),
            identity::<List<u8>>(List::literal(b">")),
            comma_join(xs.clone()),
        )
    }
}

pub fn braces(s: List<u8>) -> List<u8> {
    if (crate::Bytes::text_equal(s.clone(), identity::<List<u8>>(List::nil()))) {
        identity::<List<u8>>(List::literal(b"{}"))
    } else {
        append(
            identity::<List<u8>>(List::literal(b"{ ")),
            append(s.clone(), identity::<List<u8>>(List::literal(b" }"))),
        )
    }
}

pub fn parens(x: List<u8>) -> List<u8> {
    enclosure(
        identity::<List<u8>>(List::literal(b"(")),
        identity::<List<u8>>(List::literal(b")")),
        x.clone(),
    )
}

pub fn newline() -> List<u8> {
    identity::<List<u8>>(List::literal(b"\n"))
}

pub fn integer_type_text(t: IntTy) -> List<u8> {
    match (find(
        ({
            Rc::new(move |a: (List<u8>, IntTy)| -> bool {
                {
                    let (_, u) = a.clone();
                    crate::util::equal_int_ty_borrowed(&u, &t)
                }
            })
        }) as Rc<dyn Fn((List<u8>, IntTy)) -> bool>,
        int_types(),
    )) {
        Option::<(List<u8>, IntTy)>::None => identity::<List<u8>>(List::nil()),
        Option::Some((s, _)) => s.clone(),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn name_text(tab: Symtab, n: u64) -> List<u8> {
    source_chars(match (spelling(tab.clone(), n)) {
        Option::<List<u8>>::None => identity::<List<u8>>(List::nil()),
        Option::Some(a) => id(a.clone()),
        _ => panic!("non-exhaustive match"),
    })
}

pub fn lifetime_text(tab: Symtab, x1: Lt) -> List<u8> {
    crate::printer::lifetime_text_borrowed(&tab, &x1)
}

pub(crate) fn lifetime_text_borrowed(tab: &Symtab, x1: &Lt) -> List<u8> {
    match ((tab, x1)) {
        (_, Lt::LtStatic) => identity::<List<u8>>(List::literal(b"'static")),
        (_, Lt::LtAnon) => identity::<List<u8>>(List::literal(b"'_")),
        (tab, Lt::LtNamed(n)) => {
            identity::<List<u8>>(List::cons(b'\'', name_text((*tab).clone(), *n)))
        }
    }
}

pub fn decimal_text(n: BigInt) -> List<u8> {
    let digit = nth(
        identity::<List<u8>>(List::literal(b"0123456789")),
        modulo_nat(
            n.clone(),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
    );
    if (n.clone()
        < (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]).clone()) {
            k => {
                if (k <= BigInt::ZERO) {
                    BigInt::ZERO
                } else {
                    k
                }
            }
        }))
    {
        identity::<List<u8>>(List::cons(digit.clone(), identity::<List<u8>>(List::nil())))
    } else {
        append(
            decimal_text(divide_nat(
                n,
                match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]).clone()) {
                    k => {
                        if (k <= BigInt::ZERO) {
                            BigInt::ZERO
                        } else {
                            k
                        }
                    }
                },
            )),
            identity::<List<u8>>(List::cons(digit.clone(), identity::<List<u8>>(List::nil()))),
        )
    }
}

pub fn tuple_text(xa: List<List<u8>>) -> List<u8> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(List<u8>, List<List<u8>>)>::None => {
            parens(comma_join(identity::<List<List<u8>>>(List::nil())))
        }
        Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
            Option::<(List<u8>, List<List<u8>>)>::None => {
                parens(append(y.clone(), identity::<List<u8>>(List::literal(b","))))
            }
            Option::Some((ya, ysa)) => parens(comma_join(identity::<List<List<u8>>>(List::cons(
                y.clone(),
                identity::<List<List<u8>>>(List::cons(ya.clone(), ysa.clone())),
            )))),
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn path_text(tab: Symtab, p: List<u64>) -> List<u8> {
    text_join(
        identity::<List<u8>>(List::literal(b"::")),
        mapa(
            ({
                let tab_cap = tab.clone();
                Rc::new(move |a: u64| -> List<u8> { name_text(tab_cap.clone(), a) })
            }) as Rc<dyn Fn(u64) -> List<u8>>,
            p.clone(),
        ),
    )
}

pub fn mut_text(x0: Mut) -> List<u8> {
    crate::printer::mut_text_borrowed(&x0)
}

pub(crate) fn mut_text_borrowed(x0: &Mut) -> List<u8> {
    match (x0) {
        Mut::Shared => identity::<List<u8>>(List::nil()),
        Mut::Mut => identity::<List<u8>>(List::literal(b"mut ")),
    }
}

pub fn type_text(tab: Symtab, x1: Ty) -> List<u8> {
    crate::printer::type_text_borrowed(&tab, x1)
}

pub(crate) fn type_text_borrowed(tab: &Symtab, x1: Ty) -> List<u8> {
    match ((tab, x1)) {
        (_, Ty::TyUnit) => identity::<List<u8>>(List::literal(b"()")),
        (_, Ty::TyBool) => identity::<List<u8>>(List::literal(b"bool")),
        (_, Ty::TyInt(t)) => integer_type_text(t),
        (_, Ty::TyBigInt) => identity::<List<u8>>(List::literal(b"BigInt")),
        (_, Ty::TyStr) => identity::<List<u8>>(List::literal(b"str")),
        (_, Ty::TyNever) => identity::<List<u8>>(List::literal(b"!")),
        (tab, Ty::TyTuple(p0)) => {
            let ts = *p0;
            tuple_text(mapa(
                ({
                    let tab_cap = (*tab).clone();
                    Rc::new(move |a: Ty| -> List<u8> {
                        crate::printer::type_text_borrowed(&tab_cap.clone(), a.clone())
                    })
                }) as Rc<dyn Fn(Ty) -> List<u8>>,
                ts.clone(),
            ))
        }
        (tab, Ty::TyRef(l, m, p0)) => {
            let t = *p0;
            append(
                identity::<List<u8>>(List::literal(b"&")),
                append(
                    match (l) {
                        Option::<Lt>::None => identity::<List<u8>>(List::nil()),
                        Option::Some(la) => append(
                            crate::printer::lifetime_text_borrowed(&(*tab).clone(), &la),
                            identity::<List<u8>>(List::literal(b" ")),
                        ),
                        _ => panic!("non-exhaustive match"),
                    },
                    append(
                        crate::printer::mut_text_borrowed(&m),
                        crate::printer::type_text_borrowed(&(*tab).clone(), t.clone()),
                    ),
                ),
            )
        }
        (tab, Ty::TyBox(p0)) => {
            let t = *p0;
            append(
                identity::<List<u8>>(List::literal(b"::std::boxed::Box")),
                angles(identity::<List<List<u8>>>(List::cons(
                    crate::printer::type_text_borrowed(&(*tab).clone(), t.clone()),
                    identity::<List<List<u8>>>(List::nil()),
                ))),
            )
        }
        (tab, Ty::TyRc(p0)) => {
            let t = *p0;
            append(
                identity::<List<u8>>(List::literal(b"::std::rc::Rc")),
                angles(identity::<List<List<u8>>>(List::cons(
                    crate::printer::type_text_borrowed(&(*tab).clone(), t.clone()),
                    identity::<List<List<u8>>>(List::nil()),
                ))),
            )
        }
        (tab, Ty::TyDynFn(p0, p1)) => {
            let args = *p0;
            let ret = *p1;
            append(
                identity::<List<u8>>(List::literal(b"dyn Fn")),
                append(
                    parens(comma_join(mapa(
                        ({
                            let tab_cap = (*tab).clone();
                            Rc::new(move |a: Ty| -> List<u8> {
                                crate::printer::type_text_borrowed(&tab_cap.clone(), a.clone())
                            })
                        }) as Rc<dyn Fn(Ty) -> List<u8>>,
                        args.clone(),
                    ))),
                    append(
                        identity::<List<u8>>(List::literal(b" -> ")),
                        crate::printer::type_text_borrowed(&(*tab).clone(), ret.clone()),
                    ),
                ),
            )
        }
        (tab, Ty::TyPhantom(p0)) => {
            let t = *p0;
            append(
                identity::<List<u8>>(List::literal(b"::std::marker::PhantomData")),
                angles(identity::<List<List<u8>>>(List::cons(
                    crate::printer::type_text_borrowed(&(*tab).clone(), t.clone()),
                    identity::<List<List<u8>>>(List::nil()),
                ))),
            )
        }
        (tab, Ty::TyContainer(p, _, p0)) => {
            let t = *p0;
            append(
                path_text((*tab).clone(), p.clone()),
                angles(identity::<List<List<u8>>>(List::cons(
                    crate::printer::type_text_borrowed(&(*tab).clone(), t.clone()),
                    identity::<List<List<u8>>>(List::nil()),
                ))),
            )
        }
        (tab, Ty::TyAdt(p, p0)) => {
            let ts = *p0;
            append(
                path_text(
                    (*tab).clone(),
                    crate::util::written_path_borrowed(&p.clone()),
                ),
                angles(mapa(
                    ({
                        let tab_cap = (*tab).clone();
                        Rc::new(move |a: Ty| -> List<u8> {
                            crate::printer::type_text_borrowed(&tab_cap.clone(), a.clone())
                        })
                    }) as Rc<dyn Fn(Ty) -> List<u8>>,
                    ts.clone(),
                )),
            )
        }
        (tab, Ty::TySlice(p0)) => {
            let t = *p0;
            enclosure(
                identity::<List<u8>>(List::literal(b"[")),
                identity::<List<u8>>(List::literal(b"]")),
                crate::printer::type_text_borrowed(&(*tab).clone(), t.clone()),
            )
        }
        (tab, Ty::TyArray(p0, n)) => {
            let t = *p0;
            enclosure(
                identity::<List<u8>>(List::literal(b"[")),
                identity::<List<u8>>(List::literal(b"]")),
                append(
                    crate::printer::type_text_borrowed(&(*tab).clone(), t.clone()),
                    append(identity::<List<u8>>(List::literal(b"; ")), decimal_text(n)),
                ),
            )
        }
        (tab, Ty::TyVar(v)) => name_text((*tab).clone(), v),
        (_, Ty::TySelf) => identity::<List<u8>>(List::literal(b"Self")),
        (_, Ty::TyInfer) => identity::<List<u8>>(List::literal(b"_")),
    }
}

pub fn turbofish(tab: Symtab, ts: List<Ty>) -> List<u8> {
    if (null(ts.clone())) {
        identity::<List<u8>>(List::nil())
    } else {
        append(
            identity::<List<u8>>(List::literal(b"::")),
            angles(mapa(
                ({
                    let tab_cap = tab.clone();
                    Rc::new(move |a: Ty| -> List<u8> {
                        crate::printer::type_text_borrowed(&tab_cap.clone(), a.clone())
                    })
                }) as Rc<dyn Fn(Ty) -> List<u8>>,
                ts.clone(),
            )),
        )
    }
}

pub fn assoc_path_text(tab: Symtab, p: PathRef, ts: List<Ty>, n: u64) -> List<u8> {
    append(
        path_text(tab.clone(), crate::util::written_path_borrowed(&p.clone())),
        append(
            turbofish(tab.clone(), ts.clone()),
            append(
                identity::<List<u8>>(List::literal(b"::")),
                name_text(tab.clone(), n),
            ),
        ),
    )
}

pub fn optional_text<A>(prefix: List<u8>, f: Rc<dyn Fn(A) -> List<u8>>, x: Option<A>) -> List<u8>
where
    A: Clone + 'static,
{
    match (x.clone()) {
        Option::<A>::None => identity::<List<u8>>(List::nil()),
        Option::Some(y) => append(prefix.clone(), (*f)(y.clone())),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn text_direction_escapes() -> List<((u8, u8), List<u8>)> {
    identity::<List<((u8, u8), List<u8>)>>(List::cons(
        (
            (b'\x80', b'\xaa'),
            identity::<List<u8>>(List::literal(b"202a")),
        ),
        identity::<List<((u8, u8), List<u8>)>>(List::cons(
            (
                (b'\x80', b'\xab'),
                identity::<List<u8>>(List::literal(b"202b")),
            ),
            identity::<List<((u8, u8), List<u8>)>>(List::cons(
                (
                    (b'\x80', b'\xac'),
                    identity::<List<u8>>(List::literal(b"202c")),
                ),
                identity::<List<((u8, u8), List<u8>)>>(List::cons(
                    (
                        (b'\x80', b'\xad'),
                        identity::<List<u8>>(List::literal(b"202d")),
                    ),
                    identity::<List<((u8, u8), List<u8>)>>(List::cons(
                        (
                            (b'\x80', b'\xae'),
                            identity::<List<u8>>(List::literal(b"202e")),
                        ),
                        identity::<List<((u8, u8), List<u8>)>>(List::cons(
                            (
                                (b'\x81', b'\xa6'),
                                identity::<List<u8>>(List::literal(b"2066")),
                            ),
                            identity::<List<((u8, u8), List<u8>)>>(List::cons(
                                (
                                    (b'\x81', b'\xa7'),
                                    identity::<List<u8>>(List::literal(b"2067")),
                                ),
                                identity::<List<((u8, u8), List<u8>)>>(List::cons(
                                    (
                                        (b'\x81', b'\xa8'),
                                        identity::<List<u8>>(List::literal(b"2068")),
                                    ),
                                    identity::<List<((u8, u8), List<u8>)>>(List::cons(
                                        (
                                            (b'\x81', b'\xa9'),
                                            identity::<List<u8>>(List::literal(b"2069")),
                                        ),
                                        identity::<List<((u8, u8), List<u8>)>>(List::nil()),
                                    )),
                                )),
                            )),
                        )),
                    )),
                )),
            )),
        )),
    ))
}

pub fn escaped_char(bytes: bool, quote: u8, c: u8) -> List<u8> {
    let esc = b'\\';
    let n = nat_of_char(c);
    let hex = identity::<List<u8>>(List::literal(b"0123456789abcdef"));
    if (c == quote || c == esc.clone()) {
        identity::<List<u8>>(List::cons(
            esc.clone(),
            identity::<List<u8>>(List::cons(c, identity::<List<u8>>(List::nil()))),
        ))
    } else {
        if (n.clone()
            == (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            }))
        {
            identity::<List<u8>>(List::cons(
                esc.clone(),
                identity::<List<u8>>(List::literal(b"n")),
            ))
        } else {
            if (n.clone()
                == (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[13]).clone())
                {
                    k => {
                        if (k <= BigInt::ZERO) {
                            BigInt::ZERO
                        } else {
                            k
                        }
                    }
                }))
            {
                identity::<List<u8>>(List::cons(
                    esc.clone(),
                    identity::<List<u8>>(List::literal(b"r")),
                ))
            } else {
                if (n.clone()
                    == (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[9])
                        .clone())
                    {
                        k => {
                            if (k <= BigInt::ZERO) {
                                BigInt::ZERO
                            } else {
                                k
                            }
                        }
                    }))
                {
                    identity::<List<u8>>(List::cons(
                        esc.clone(),
                        identity::<List<u8>>(List::literal(b"t")),
                    ))
                } else {
                    if (n.clone() == BigInt::ZERO) {
                        identity::<List<u8>>(List::cons(
                            esc.clone(),
                            identity::<List<u8>>(List::literal(b"0")),
                        ))
                    } else {
                        if (n.clone()
                            < (match (num_bigint::BigInt::from_bytes_be(
                                num_bigint::Sign::Plus,
                                &[32],
                            )
                            .clone())
                            {
                                k => {
                                    if (k <= BigInt::ZERO) {
                                        BigInt::ZERO
                                    } else {
                                        k
                                    }
                                }
                            })
                            || (n.clone()
                                == (match (num_bigint::BigInt::from_bytes_be(
                                    num_bigint::Sign::Plus,
                                    &[127],
                                )
                                .clone())
                                {
                                    k => {
                                        if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                        } else {
                                            k
                                        }
                                    }
                                })
                                || bytes
                                    && (match (num_bigint::BigInt::from_bytes_be(
                                        num_bigint::Sign::Plus,
                                        &[128],
                                    )
                                    .clone())
                                    {
                                        k => {
                                            if (k <= BigInt::ZERO) {
                                                BigInt::ZERO
                                            } else {
                                                k
                                            }
                                        }
                                    }) <= n.clone()))
                        {
                            identity::<List<u8>>(List::cons(
                                esc.clone(),
                                identity::<List<u8>>(List::cons(
                                    b'x',
                                    identity::<List<u8>>(List::cons(
                                        nth(
                                            hex.clone(),
                                            divide_nat(
                                                n.clone(),
                                                match (num_bigint::BigInt::from_bytes_be(
                                                    num_bigint::Sign::Plus,
                                                    &[16],
                                                )
                                                .clone())
                                                {
                                                    k => {
                                                        if (k <= BigInt::ZERO) {
                                                            BigInt::ZERO
                                                        } else {
                                                            k
                                                        }
                                                    }
                                                },
                                            ),
                                        ),
                                        identity::<List<u8>>(List::cons(
                                            nth(
                                                hex.clone(),
                                                modulo_nat(
                                                    n.clone(),
                                                    match (num_bigint::BigInt::from_bytes_be(
                                                        num_bigint::Sign::Plus,
                                                        &[16],
                                                    )
                                                    .clone())
                                                    {
                                                        k => {
                                                            if (k <= BigInt::ZERO) {
                                                                BigInt::ZERO
                                                            } else {
                                                                k
                                                            }
                                                        }
                                                    },
                                                ),
                                            ),
                                            identity::<List<u8>>(List::nil()),
                                        )),
                                    )),
                                )),
                            ))
                        } else {
                            identity::<List<u8>>(List::cons(c, identity::<List<u8>>(List::nil())))
                        }
                    }
                }
            }
        }
    }
}

pub fn escaped_string_content(xa: List<u8>) -> List<u8> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(u8, List<u8>)>::None => maps(
            Rc::new(move |a: u8| -> List<u8> { escaped_char(false, b'"', a) })
                as Rc<dyn Fn(u8) -> List<u8>>,
            identity::<List<u8>>(List::nil()),
        ),
        Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
            Option::<(u8, List<u8>)>::None => maps(
                Rc::new(move |a: u8| -> List<u8> { escaped_char(false, b'"', a) })
                    as Rc<dyn Fn(u8) -> List<u8>>,
                identity::<List<u8>>(List::cons(y, identity::<List<u8>>(List::nil()))),
            ),
            Option::Some((ya, ysa)) => match (crate::Bytes::uncons(ysa.clone())) {
                Option::<(u8, List<u8>)>::None => maps(
                    Rc::new(move |a: u8| -> List<u8> { escaped_char(false, b'"', a) })
                        as Rc<dyn Fn(u8) -> List<u8>>,
                    identity::<List<u8>>(List::cons(
                        y,
                        identity::<List<u8>>(List::cons(ya, identity::<List<u8>>(List::nil()))),
                    )),
                ),
                Option::Some((yb, ysb)) => match (if (y == b'\xe2') {
                    map_of(text_direction_escapes(), (ya, yb))
                } else {
                    Option::<List<u8>>::None
                }) {
                    Option::<List<u8>>::None => append(
                        escaped_char(false, b'"', y),
                        escaped_string_content(identity::<List<u8>>(List::cons(
                            ya,
                            identity::<List<u8>>(List::cons(yb, ysb.clone())),
                        ))),
                    ),
                    Option::Some(digits) => identity::<List<u8>>(List::cons(
                        b'\\',
                        append(
                            identity::<List<u8>>(List::literal(b"u{")),
                            append(
                                digits.clone(),
                                append(
                                    identity::<List<u8>>(List::literal(b"}")),
                                    escaped_string_content(ysb.clone()),
                                ),
                            ),
                        ),
                    )),
                    _ => panic!("non-exhaustive match"),
                },
                _ => panic!("non-exhaustive match"),
            },
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn quoted_string(bs: List<u8>) -> List<u8> {
    identity::<List<u8>>(List::cons(
        b'"',
        append(
            escaped_string_content(source_chars(bs.clone())),
            identity::<List<u8>>(List::literal(b"\"")),
        ),
    ))
}

pub fn quoted_bytes(bytes: bool, q: u8, bs: List<u8>) -> List<u8> {
    identity::<List<u8>>(List::cons(
        q,
        append(
            maps(
                ({ Rc::new(move |a: u8| -> List<u8> { escaped_char(bytes, q, a) }) })
                    as Rc<dyn Fn(u8) -> List<u8>>,
                source_chars(bs.clone()),
            ),
            identity::<List<u8>>(List::cons(q, identity::<List<u8>>(List::nil()))),
        ),
    ))
}

pub fn integer_text(i: BigInt) -> List<u8> {
    append(
        if (i.clone() < zero_int()) {
            identity::<List<u8>>(List::literal(b"-"))
        } else {
            identity::<List<u8>>(List::nil())
        },
        decimal_text(nat(abs_int(i))),
    )
}

pub fn literal_text(x0: Lit) -> List<u8> {
    match (x0) {
        Lit::LUnit => identity::<List<u8>>(List::literal(b"()")),
        Lit::LBool(b) => {
            if (b) {
                identity::<List<u8>>(List::literal(b"true"))
            } else {
                identity::<List<u8>>(List::literal(b"false"))
            }
        }
        Lit::LInt(n, t) => append(
            integer_text(n),
            optional_text(
                identity::<List<u8>>(List::nil()),
                Rc::new(move |a: IntTy| -> List<u8> { integer_type_text(a) })
                    as Rc<dyn Fn(IntTy) -> List<u8>>,
                t,
            ),
        ),
        Lit::LChar(n) => {
            if (n.clone()
                < (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[128]).clone())
                {
                    k => {
                        if (k <= BigInt::ZERO) {
                            BigInt::ZERO
                        } else {
                            k
                        }
                    }
                }))
            {
                quoted_bytes(
                    false,
                    b'\'',
                    identity::<List<u8>>(List::cons(
                        char_of_nat(n),
                        identity::<List<u8>>(List::nil()),
                    )),
                )
            } else {
                append(
                    identity::<List<u8>>(List::literal(b"'\\")),
                    append(
                        identity::<List<u8>>(List::literal(b"u{")),
                        append(
                            {
                                let hex = identity::<List<u8>>(List::literal(b"0123456789abcdef"));
                                crate::runtime::Product_Type::snd_borrowed(&identity::<(List<u8>,
                  List<u8>)>(crate::Bytes::byte_span(Rc::new(move |a: u8| -> bool {
                        b'0' == a
                      }) as Rc<dyn Fn(u8) -> bool>, mapa(({
                          let n_cap = n;
                          let hex_cap = hex.clone();
                          Rc::new(move |i: BigInt| -> u8 {
                              nth(hex_cap.clone(), modulo_nat(divide_nat(n_cap.clone(),
                                    power(match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                          &[16]).clone()) {
                                        k => if (k <= BigInt::ZERO) {
                                          BigInt::ZERO
                                        } else {
                                          k
                                        }
                                      }, i)), match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                      &[16]).clone()) {
                                    k => if (k <= BigInt::ZERO) {
                                      BigInt::ZERO
                                    } else {
                                      k
                                    }
                                  }))
                            })
                        }) as Rc<dyn Fn(BigInt) -> u8>, identity::<List<BigInt>>(List::cons(match (num_bigint::BigInt::from_bytes_be(
                              num_bigint::Sign::Plus, &[5]).clone()) {
                            k => if (k <= BigInt::ZERO) {
                              BigInt::ZERO
                            } else {
                              k
                            }
                          }, identity::<List<BigInt>>(List::cons(match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                  &[4]).clone()) {
                                k => if (k <= BigInt::ZERO) {
                                  BigInt::ZERO
                                } else {
                                  k
                                }
                              }, identity::<List<BigInt>>(List::cons(match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                      &[3]).clone()) {
                                    k => if (k <= BigInt::ZERO) {
                                      BigInt::ZERO
                                    } else {
                                      k
                                    }
                                  }, identity::<List<BigInt>>(List::cons(match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                          &[2]).clone()) {
                                        k => if (k <= BigInt::ZERO) {
                                          BigInt::ZERO
                                        } else {
                                          k
                                        }
                                      }, identity::<List<BigInt>>(List::cons(<BigInt as One>::one(),
                                          identity::<List<BigInt>>(List::cons(BigInt::ZERO, identity::<List<BigInt>>(List::nil())))))))))))))))))
                            },
                            identity::<List<u8>>(List::literal(b"}'")),
                        ),
                    ),
                )
            }
        }
        Lit::LByte(b) => identity::<List<u8>>(List::cons(
            b'b',
            quoted_bytes(
                true,
                b'\'',
                identity::<List<u8>>(List::cons(b, identity::<List<u8>>(List::nil()))),
            ),
        )),
        Lit::LStr(bs) => quoted_string(bs.clone()),
        Lit::LByteStr(bs) => {
            identity::<List<u8>>(List::cons(b'b', quoted_bytes(true, b'"', bs.clone())))
        }
    }
}

pub fn ident_text(tab: Symtab, x1: Ident) -> List<u8> {
    crate::printer::ident_text_borrowed(&tab, &x1)
}

pub(crate) fn ident_text_borrowed(tab: &Symtab, x1: &Ident) -> List<u8> {
    match ((tab, x1)) {
        (tab, Ident::Raw(s)) => name_text((*tab).clone(), *s),
        (tab, Ident::Local(s, _)) => name_text((*tab).clone(), *s),
        (tab, Ident::Global(s, _)) => name_text((*tab).clone(), *s),
        (_, Ident::Gen(n)) => append(
            identity::<List<u8>>(List::literal(b"__rustlight_gen_")),
            decimal_text(BigInt::from(*n)),
        ),
    }
}

pub fn pattern_text_in(tab: Symtab, nested: bool, x2: Pat) -> List<u8> {
    crate::printer::pattern_text_in_borrowed(&tab, nested, x2)
}

pub(crate) fn pattern_text_in_borrowed(tab: &Symtab, nested: bool, x2: Pat) -> List<u8> {
    match ((tab, nested, x2)) {
        (_, _, Pat::PWild) => identity::<List<u8>>(List::literal(b"_")),
        (tab, _, Pat::PRawIdent(n)) => name_text((*tab).clone(), n),
        (tab, _, Pat::PVar(m, x)) => append(
            crate::printer::mut_text_borrowed(&m),
            crate::printer::ident_text_borrowed(&(*tab).clone(), &x.clone()),
        ),
        (tab, _, Pat::PAt(m, x, p0)) => {
            let p = *p0;
            append(
                crate::printer::mut_text_borrowed(&m),
                append(
                    crate::printer::ident_text_borrowed(&(*tab).clone(), &x.clone()),
                    append(
                        identity::<List<u8>>(List::literal(b" @ ")),
                        parens(crate::printer::pattern_text_in_borrowed(
                            &(*tab).clone(),
                            false,
                            p.clone(),
                        )),
                    ),
                ),
            )
        }
        (_, _, Pat::PLit(l)) => literal_text(l.clone()),
        (tab, _, Pat::PRef(m, p0)) => {
            let p = *p0;
            append(
                identity::<List<u8>>(List::literal(b"&")),
                append(
                    crate::printer::mut_text_borrowed(&m),
                    parens(crate::printer::pattern_text_in_borrowed(
                        &(*tab).clone(),
                        false,
                        p.clone(),
                    )),
                ),
            )
        }
        (tab, _, Pat::PTuple(p0)) => {
            let ps = *p0;
            tuple_text(mapa(
                ({
                    let tab_cap = (*tab).clone();
                    Rc::new(move |a: Pat| -> List<u8> {
                        crate::printer::pattern_text_in_borrowed(&tab_cap.clone(), false, a.clone())
                    })
                }) as Rc<dyn Fn(Pat) -> List<u8>>,
                ps.clone(),
            ))
        }
        (tab, _, Pat::PAssocUnit(p, ts, n)) => {
            assoc_path_text((*tab).clone(), p.clone(), ts.clone(), n)
        }
        (tab, _, Pat::PCtor(p, p0)) => {
            let ps = *p0;
            append(
                path_text(
                    (*tab).clone(),
                    crate::util::written_path_borrowed(&p.clone()),
                ),
                match (crate::runtime::Option::map_option_borrowed(
                    ({
                        let tab_cap = (*tab).clone();
                        Rc::new(move |a: List<Pat>| -> List<List<u8>> {
                            mapa(
                                ({
                                    let tab_capa = tab_cap.clone();
                                    Rc::new(move |aa: Pat| -> List<u8> {
                                        crate::printer::pattern_text_in_borrowed(
                                            &tab_capa.clone(),
                                            false,
                                            aa.clone(),
                                        )
                                    })
                                }) as Rc<dyn Fn(Pat) -> List<u8>>,
                                a.clone(),
                            )
                        })
                    }) as Rc<dyn Fn(List<Pat>) -> List<List<u8>>>,
                    &ps.clone(),
                )) {
                    Option::<List<List<u8>>>::None => identity::<List<u8>>(List::nil()),
                    Option::Some(a) => (*comp(
                        Rc::new(move |aa: List<u8>| -> List<u8> { parens(aa.clone()) })
                            as Rc<dyn Fn(List<u8>) -> List<u8>>,
                        Rc::new(move |aa: List<List<u8>>| -> List<u8> { comma_join(aa.clone()) })
                            as Rc<dyn Fn(List<List<u8>>) -> List<u8>>,
                    ))(a.clone()),
                    _ => panic!("non-exhaustive match"),
                },
            )
        }
        (tab, _, Pat::PStruct(p, p0, rest)) => {
            let fs = *p0;
            append(
                path_text(
                    (*tab).clone(),
                    crate::util::written_path_borrowed(&p.clone()),
                ),
                append(
                    identity::<List<u8>>(List::literal(b" ")),
                    braces(comma_join(append(
                        mapa(
                            ({
                                let tab_cap = (*tab).clone();
                                Rc::new(move |a: (u64, List<u8>)| -> List<u8> {
                                    {
                                        let (n, s) = a.clone();
                                        append(
                                            name_text(tab_cap.clone(), n),
                                            append(
                                                identity::<List<u8>>(List::literal(b": ")),
                                                s.clone(),
                                            ),
                                        )
                                    }
                                })
                            })
                                as Rc<dyn Fn((u64, List<u8>)) -> List<u8>>,
                            mapa(
                                ({
                                    let tab_cap = (*tab).clone();
                                    Rc::new(move |a: (u64, Pat)| -> (u64, List<u8>) {
                                        map_prod(
                                            Rc::new(move |aa: u64| -> u64 { id(aa) })
                                                as Rc<dyn Fn(u64) -> u64>,
                                            ({
                                                let tab_capa = tab_cap.clone();
                                                Rc::new(move |aa: Pat| -> List<u8> {
                                                    crate::printer::pattern_text_in_borrowed(
                                                        &tab_capa.clone(),
                                                        false,
                                                        aa.clone(),
                                                    )
                                                })
                                            })
                                                as Rc<dyn Fn(Pat) -> List<u8>>,
                                            a.clone(),
                                        )
                                    })
                                })
                                    as Rc<dyn Fn((u64, Pat)) -> (u64, List<u8>)>,
                                fs.clone(),
                            ),
                        ),
                        if (rest) {
                            identity::<List<List<u8>>>(List::cons(
                                identity::<List<u8>>(List::literal(b"..")),
                                identity::<List<List<u8>>>(List::nil()),
                            ))
                        } else {
                            identity::<List<List<u8>>>(List::nil())
                        },
                    ))),
                ),
            )
        }
        (tab, nested, Pat::POr(p0)) => {
            let ps = *p0;
            {
                let alternatives = text_join(
                    identity::<List<u8>>(List::literal(b" | ")),
                    mapa(
                        ({
                            let tab_cap = (*tab).clone();
                            Rc::new(move |a: Pat| -> List<u8> {
                                crate::printer::pattern_text_in_borrowed(
                                    &tab_cap.clone(),
                                    true,
                                    a.clone(),
                                )
                            })
                        }) as Rc<dyn Fn(Pat) -> List<u8>>,
                        ps.clone(),
                    ),
                );
                if (nested) {
                    parens(alternatives.clone())
                } else {
                    alternatives.clone()
                }
            }
        }
        (_, _, Pat::PRange(lo, kind, hi)) => append(
            optional_text(
                identity::<List<u8>>(List::nil()),
                Rc::new(move |a: Lit| -> List<u8> { literal_text(a.clone()) })
                    as Rc<dyn Fn(Lit) -> List<u8>>,
                lo.clone(),
            ),
            append(
                match (kind) {
                    RangeK::HalfOpen => identity::<List<u8>>(List::literal(b"..")),
                    RangeK::Closed => identity::<List<u8>>(List::literal(b"..=")),
                },
                optional_text(
                    identity::<List<u8>>(List::nil()),
                    Rc::new(move |a: Lit| -> List<u8> { literal_text(a.clone()) })
                        as Rc<dyn Fn(Lit) -> List<u8>>,
                    hi.clone(),
                ),
            ),
        ),
    }
}

pub fn pattern_text(tab: Symtab, p: Pat) -> List<u8> {
    crate::printer::pattern_text_in_borrowed(&tab.clone(), false, p.clone())
}

pub fn if_clause_text(tab: Symtab, clause: (Option<Pat>, List<u8>)) -> List<u8> {
    {
        let (p, s) = clause.clone();
        append(
            match (p.clone()) {
                Option::<Pat>::None => identity::<List<u8>>(List::nil()),
                Option::Some(pa) => append(
                    identity::<List<u8>>(List::literal(b"let ")),
                    append(
                        pattern_text(tab.clone(), pa.clone()),
                        identity::<List<u8>>(List::literal(b" = ")),
                    ),
                ),
                _ => panic!("non-exhaustive match"),
            },
            parens(s.clone()),
        )
    }
}

pub fn parenthesize(context_prec: BigInt, prec: BigInt, s: List<u8>) -> List<u8> {
    crate::printer::parenthesize_borrowed(&context_prec, &prec, s)
}

pub(crate) fn parenthesize_borrowed(context_prec: &BigInt, prec: &BigInt, s: List<u8>) -> List<u8> {
    if ((*prec).clone() < *context_prec) {
        parens(s.clone())
    } else {
        s.clone()
    }
}

pub fn ends_in_cast(x0: Expr) -> bool {
    {
        let Expr::Expr(p0, _) = x0;
        match (*p0) {
            Ekind::ECast(_, _) => true,
            Ekind::EBinOp(_, _, p0c) => {
                let r = *p0c;
                ends_in_cast(r.clone())
            }
            Ekind::ELit(_) => false,
            Ekind::EVar(_) => false,
            Ekind::EPath(_, _) => false,
            Ekind::EAssocPath(_, _, _) => false,
            Ekind::ETuple(_) => false,
            Ekind::EArray(_) => false,
            Ekind::ECtor(_, _, _) => false,
            Ekind::EStruct(_, _, _) => false,
            Ekind::EField(_, _) => false,
            Ekind::EIndex(_, _) => false,
            Ekind::EUnOp(_, _) => false,
            Ekind::EBorrow(_, _) => false,
            Ekind::ECall(_, _, _) => false,
            Ekind::EMethod(_, _, _, _, _) => false,
            Ekind::ETraitCall(_, _, _, _, _) => false,
            Ekind::EIdentity(_, _, _) => false,
            Ekind::EBoxNew(_, _) => false,
            Ekind::ERcNew(_, _) => false,
            Ekind::EPanic(_) => false,
            Ekind::EClosure(_, _, _, _) => false,
            Ekind::EBlock(_) => false,
            Ekind::EIf(_, _, _) => false,
            Ekind::EIfLet(_, _, _, _) => false,
            Ekind::EIfLetChain(_, _, _) => false,
            Ekind::EMatch(_, _) => false,
            Ekind::ELoop(_) => false,
            Ekind::EWhile(_, _) => false,
            Ekind::EAssign(_, _) => false,
            Ekind::EAssignOp(_, _, _) => false,
            _ => panic!("non-exhaustive match"),
        }
    }
}

pub fn member_text(tab: Symtab, x1: Member) -> List<u8> {
    crate::printer::member_text_borrowed(&tab, &x1)
}

pub(crate) fn member_text_borrowed(tab: &Symtab, x1: &Member) -> List<u8> {
    match ((tab, x1)) {
        (tab, Member::NamedField(n)) => name_text((*tab).clone(), *n),
        (_, Member::TupleIdx(n)) => decimal_text(BigInt::from(*n)),
    }
}

pub fn unary_text(x0: Uop) -> List<u8> {
    crate::printer::unary_text_borrowed(&x0)
}

pub(crate) fn unary_text_borrowed(x0: &Uop) -> List<u8> {
    match (x0) {
        Uop::OpNeg => identity::<List<u8>>(List::literal(b"-")),
        Uop::OpNot => identity::<List<u8>>(List::literal(b"!")),
        Uop::OpDeref => identity::<List<u8>>(List::literal(b"*")),
    }
}

pub fn bound_text(tab: Symtab, x1: Bound) -> List<u8> {
    crate::printer::bound_text_borrowed(&tab, &x1)
}

pub(crate) fn bound_text_borrowed(tab: &Symtab, x1: &Bound) -> List<u8> {
    match ((tab, x1)) {
        (tab, Bound::BTrait(p, ts)) => append(
            path_text((*tab).clone(), (*p).clone()),
            angles(mapa(
                ({
                    let tab_cap = (*tab).clone();
                    Rc::new(move |a: Ty| -> List<u8> {
                        crate::printer::type_text_borrowed(&tab_cap.clone(), a.clone())
                    })
                }) as Rc<dyn Fn(Ty) -> List<u8>>,
                (*ts).clone(),
            )),
        ),
        (tab, Bound::BLifetime(l)) => crate::printer::lifetime_text_borrowed(&(*tab).clone(), l),
    }
}

pub fn bounds_text(tab: Symtab, bs: List<Bound>) -> List<u8> {
    text_join(
        identity::<List<u8>>(List::literal(b" + ")),
        mapa(
            ({
                let tab_cap = tab.clone();
                Rc::new(move |a: Bound| -> List<u8> {
                    crate::printer::bound_text_borrowed(&tab_cap.clone(), &a.clone())
                })
            }) as Rc<dyn Fn(Bound) -> List<u8>>,
            bs.clone(),
        ),
    )
}

pub fn gparam_text(tab: Symtab, x1: Gparam) -> List<u8> {
    crate::printer::gparam_text_borrowed(&tab, &x1)
}

pub(crate) fn gparam_text_borrowed(tab: &Symtab, x1: &Gparam) -> List<u8> {
    match ((tab, x1)) {
        (tab, Gparam::GPType(n, bs)) => append(
            name_text((*tab).clone(), *n),
            if (null((*bs).clone())) {
                identity::<List<u8>>(List::nil())
            } else {
                append(
                    identity::<List<u8>>(List::literal(b": ")),
                    bounds_text((*tab).clone(), (*bs).clone()),
                )
            },
        ),
        (tab, Gparam::GPLifetime(l)) => crate::printer::lifetime_text_borrowed(&(*tab).clone(), l),
    }
}

pub fn predicate_text(tab: Symtab, x1: Wpred) -> List<u8> {
    crate::printer::predicate_text_borrowed(&tab, &x1)
}

pub(crate) fn predicate_text_borrowed(tab: &Symtab, x1: &Wpred) -> List<u8> {
    match ((tab, x1)) {
        (tab, Wpred::WType(t, bs)) => append(
            crate::printer::type_text_borrowed(&(*tab).clone(), (*t).clone()),
            append(
                identity::<List<u8>>(List::literal(b": ")),
                bounds_text((*tab).clone(), (*bs).clone()),
            ),
        ),
        (tab, Wpred::WLifetime(l, ls)) => append(
            crate::printer::lifetime_text_borrowed(&(*tab).clone(), l),
            append(
                identity::<List<u8>>(List::literal(b": ")),
                text_join(
                    identity::<List<u8>>(List::literal(b" + ")),
                    mapa(
                        ({
                            let tab_cap = (*tab).clone();
                            Rc::new(move |a: Lt| -> List<u8> {
                                crate::printer::lifetime_text_borrowed(&tab_cap.clone(), &a)
                            })
                        }) as Rc<dyn Fn(Lt) -> List<u8>>,
                        (*ls).clone(),
                    ),
                ),
            ),
        ),
    }
}

pub fn where_text(tab: Symtab, ws: List<Wpred>) -> List<u8> {
    if (null(ws.clone())) {
        identity::<List<u8>>(List::nil())
    } else {
        append(
            identity::<List<u8>>(List::literal(b" where ")),
            comma_join(mapa(
                ({
                    let tab_cap = tab.clone();
                    Rc::new(move |a: Wpred| -> List<u8> {
                        crate::printer::predicate_text_borrowed(&tab_cap.clone(), &a.clone())
                    })
                }) as Rc<dyn Fn(Wpred) -> List<u8>>,
                ws.clone(),
            )),
        )
    }
}

pub fn signature_text(tab: Symtab, x1: FnSig) -> List<u8> {
    let (tab, FnSig::FnSig(n, gs, args, ret, ws)) = (tab, x1);
    append(
        identity::<List<u8>>(List::literal(b"fn ")),
        append(
            name_text(tab.clone(), n),
            append(
                angles(mapa(
                    ({
                        let tab_cap = tab.clone();
                        Rc::new(move |a: Gparam| -> List<u8> {
                            crate::printer::gparam_text_borrowed(&tab_cap.clone(), &a.clone())
                        })
                    }) as Rc<dyn Fn(Gparam) -> List<u8>>,
                    gs.clone(),
                )),
                append(
                    parens(comma_join(mapa(
                        ({
                            let tab_cap = tab.clone();
                            Rc::new(move |a: (Pat, Ty)| -> List<u8> {
                                {
                                    let (p, t) = a.clone();
                                    append(
                                        crate::printer::pattern_text_in_borrowed(
                                            &tab_cap.clone(),
                                            true,
                                            p.clone(),
                                        ),
                                        append(
                                            identity::<List<u8>>(List::literal(b": ")),
                                            crate::printer::type_text_borrowed(
                                                &tab_cap.clone(),
                                                t.clone(),
                                            ),
                                        ),
                                    )
                                }
                            })
                        }) as Rc<dyn Fn((Pat, Ty)) -> List<u8>>,
                        args.clone(),
                    ))),
                    append(
                        optional_text(
                            identity::<List<u8>>(List::literal(b" -> ")),
                            ({
                                let tab_cap = tab.clone();
                                Rc::new(move |a: Ty| -> List<u8> {
                                    crate::printer::type_text_borrowed(&tab_cap.clone(), a.clone())
                                })
                            }) as Rc<dyn Fn(Ty) -> List<u8>>,
                            ret.clone(),
                        ),
                        where_text(tab.clone(), ws.clone()),
                    ),
                ),
            ),
        ),
    )
}

pub fn derive_text(x0: Derive) -> List<u8> {
    crate::printer::derive_text_borrowed(&x0)
}

pub(crate) fn derive_text_borrowed(x0: &Derive) -> List<u8> {
    match (x0) {
        Derive::DClone => identity::<List<u8>>(List::literal(b"Clone")),
        Derive::DCopy => identity::<List<u8>>(List::literal(b"Copy")),
        Derive::DPartialEq => identity::<List<u8>>(List::literal(b"PartialEq")),
        Derive::DEq => identity::<List<u8>>(List::literal(b"Eq")),
        Derive::DDebug => identity::<List<u8>>(List::literal(b"Debug")),
    }
}

pub fn lint_path_text(x0: LintPath) -> List<u8> {
    crate::printer::lint_path_text_borrowed(&x0)
}

pub(crate) fn lint_path_text_borrowed(x0: &LintPath) -> List<u8> {
    let LintPath::LintPath(ps) = x0;
    text_join(identity::<List<u8>>(List::literal(b"::")), (*ps).clone())
}

pub fn lint_text(x0: LintSettings) -> List<u8> {
    let LintSettings::LintSettings(ps, reason) = x0;
    append(
        identity::<List<u8>>(List::literal(b"allow")),
        parens(comma_join(append(
            mapa(
                Rc::new(move |a: LintPath| -> List<u8> {
                    crate::printer::lint_path_text_borrowed(&a.clone())
                }) as Rc<dyn Fn(LintPath) -> List<u8>>,
                ps.clone(),
            ),
            match (reason.clone()) {
                Option::<List<u8>>::None => identity::<List<List<u8>>>(List::nil()),
                Option::Some(s) => identity::<List<List<u8>>>(List::cons(
                    append(
                        identity::<List<u8>>(List::literal(b"reason = ")),
                        quoted_string(s.clone()),
                    ),
                    identity::<List<List<u8>>>(List::nil()),
                )),
                _ => panic!("non-exhaustive match"),
            },
        ))),
    )
}

pub fn attr_text(x0: Attr) -> List<u8> {
    crate::printer::attr_text_borrowed(&x0)
}

pub(crate) fn attr_text_borrowed(x0: &Attr) -> List<u8> {
    match (x0) {
        Attr::Inline => append(identity::<List<u8>>(List::literal(b"#[inline]")), newline()),
        Attr::Derive(ds) => append(
            identity::<List<u8>>(List::literal(b"#[derive")),
            append(
                parens(comma_join(mapa(
                    Rc::new(move |a: Derive| -> List<u8> {
                        crate::printer::derive_text_borrowed(&a)
                    }) as Rc<dyn Fn(Derive) -> List<u8>>,
                    (*ds).clone(),
                ))),
                append(identity::<List<u8>>(List::literal(b"]")), newline()),
            ),
        ),
        Attr::Allow(spec) => append(
            identity::<List<u8>>(List::literal(b"#[")),
            append(
                lint_text((*spec).clone()),
                append(identity::<List<u8>>(List::literal(b"]")), newline()),
            ),
        ),
    }
}

pub fn vis_text(x0: Vis) -> List<u8> {
    crate::printer::vis_text_borrowed(&x0)
}

pub(crate) fn vis_text_borrowed(x0: &Vis) -> List<u8> {
    match (x0) {
        Vis::Priv => identity::<List<u8>>(List::nil()),
        Vis::Pub => identity::<List<u8>>(List::literal(b"pub ")),
        Vis::PubCrate => identity::<List<u8>>(List::literal(b"pub(crate) ")),
    }
}

pub fn else_text(alt: Option<Expr>, printed: Option<List<u8>>) -> List<u8> {
    match (printed.clone()) {
        Option::<List<u8>>::None => identity::<List<u8>>(List::nil()),
        Option::Some(s) => append(
            identity::<List<u8>>(List::literal(b" else ")),
            match (alt.clone()) {
                Option::None => braces(s.clone()),
                Option::Some(p0) => {
                    let Expr::Expr(p1, _) = p0;
                    match (*p1) {
                        Ekind::ELit(_) => braces(s.clone()),
                        Ekind::EVar(_) => braces(s.clone()),
                        Ekind::EPath(_, _) => braces(s.clone()),
                        Ekind::EAssocPath(_, _, _) => braces(s.clone()),
                        Ekind::ETuple(_) => braces(s.clone()),
                        Ekind::EArray(_) => braces(s.clone()),
                        Ekind::ECtor(_, _, _) => braces(s.clone()),
                        Ekind::EStruct(_, _, _) => braces(s.clone()),
                        Ekind::EField(_, _) => braces(s.clone()),
                        Ekind::EIndex(_, _) => braces(s.clone()),
                        Ekind::EUnOp(_, _) => braces(s.clone()),
                        Ekind::EBinOp(_, _, _) => braces(s.clone()),
                        Ekind::ECast(_, _) => braces(s.clone()),
                        Ekind::EBorrow(_, _) => braces(s.clone()),
                        Ekind::ECall(_, _, _) => braces(s.clone()),
                        Ekind::EMethod(_, _, _, _, _) => braces(s.clone()),
                        Ekind::ETraitCall(_, _, _, _, _) => braces(s.clone()),
                        Ekind::EIdentity(_, _, _) => braces(s.clone()),
                        Ekind::EBoxNew(_, _) => braces(s.clone()),
                        Ekind::ERcNew(_, _) => braces(s.clone()),
                        Ekind::EPanic(_) => braces(s.clone()),
                        Ekind::EClosure(_, _, _, _) => braces(s.clone()),
                        Ekind::EBlock(_) => s.clone(),
                        Ekind::EIf(_, _, _) => s.clone(),
                        Ekind::EIfLet(_, _, _, _) => s.clone(),
                        Ekind::EIfLetChain(_, _, _) => s.clone(),
                        Ekind::EMatch(_, _) => braces(s.clone()),
                        Ekind::ELoop(_) => braces(s.clone()),
                        Ekind::EWhile(_, _) => braces(s.clone()),
                        Ekind::EAssign(_, _) => braces(s.clone()),
                        Ekind::EAssignOp(_, _, _) => braces(s.clone()),
                        _ => panic!("non-exhaustive match"),
                    }
                }
            },
        ),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn arm_text(tab: Symtab, x1: Arm) -> List<u8> {
    {
        let (tab, Arm::Arm(p, p0, p1)) = (tab, x1);
        {
            let g = *p0;
            let body = *p1;
            append(
                pattern_text(tab.clone(), p.clone()),
                append(
                    match (crate::runtime::Option::map_option_borrowed(
                        ({
                            let tab_cap = tab.clone();
                            Rc::new(move |a: Expr| -> List<u8> {
                                expression_text(tab_cap.clone(), BigInt::ZERO, a.clone())
                            })
                        }) as Rc<dyn Fn(Expr) -> List<u8>>,
                        &g.clone(),
                    )) {
                        Option::<List<u8>>::None => identity::<List<u8>>(List::nil()),
                        Option::Some(a) => {
                            append(identity::<List<u8>>(List::literal(b" if ")), a.clone())
                        }
                        _ => panic!("non-exhaustive match"),
                    },
                    append(
                        identity::<List<u8>>(List::literal(b" => ")),
                        expression_text(tab.clone(), BigInt::ZERO, body.clone()),
                    ),
                ),
            )
        }
    }
}

pub fn expression_kind_text(tab: Symtab, context_prec: BigInt, x2: Ekind) -> List<u8> {
    crate::printer::expression_kind_text_borrowed(&tab, context_prec, x2)
}

pub(crate) fn expression_kind_text_borrowed(
    tab: &Symtab,
    context_prec: BigInt,
    x2: Ekind,
) -> List<u8> {
    match ((tab, context_prec, x2)) {
        (_, _, Ekind::ELit(l)) => literal_text(l.clone()),
        (tab, _, Ekind::EVar(x)) => {
            crate::printer::ident_text_borrowed(&(*tab).clone(), &x.clone())
        }
        (tab, _, Ekind::EPath(p, ts)) => append(
            path_text(
                (*tab).clone(),
                crate::util::written_path_borrowed(&p.clone()),
            ),
            turbofish((*tab).clone(), ts.clone()),
        ),
        (tab, _, Ekind::EAssocPath(p, ts, n)) => {
            assoc_path_text((*tab).clone(), p.clone(), ts.clone(), n)
        }
        (tab, _, Ekind::ETuple(p0)) => {
            let es = *p0;
            tuple_text(mapa(
                ({
                    let tab_cap = (*tab).clone();
                    Rc::new(move |a: Expr| -> List<u8> {
                        expression_text(tab_cap.clone(), BigInt::ZERO, a.clone())
                    })
                }) as Rc<dyn Fn(Expr) -> List<u8>>,
                es.clone(),
            ))
        }
        (tab, _, Ekind::EArray(p0)) => {
            let es = *p0;
            enclosure(
                identity::<List<u8>>(List::literal(b"[")),
                identity::<List<u8>>(List::literal(b"]")),
                comma_join(mapa(
                    ({
                        let tab_cap = (*tab).clone();
                        Rc::new(move |a: Expr| -> List<u8> {
                            expression_text(tab_cap.clone(), BigInt::ZERO, a.clone())
                        })
                    }) as Rc<dyn Fn(Expr) -> List<u8>>,
                    es.clone(),
                )),
            )
        }
        (tab, _, Ekind::ECtor(p, ts, p0)) => {
            let es = *p0;
            append(
                path_text(
                    (*tab).clone(),
                    crate::util::written_path_borrowed(&p.clone()),
                ),
                append(
                    turbofish((*tab).clone(), ts.clone()),
                    if (null(es.clone())) {
                        identity::<List<u8>>(List::nil())
                    } else {
                        parens(comma_join(mapa(
                            ({
                                let tab_cap = (*tab).clone();
                                Rc::new(move |a: Expr| -> List<u8> {
                                    expression_text(tab_cap.clone(), BigInt::ZERO, a.clone())
                                })
                            }) as Rc<dyn Fn(Expr) -> List<u8>>,
                            es.clone(),
                        )))
                    },
                ),
            )
        }
        (tab, context_prec, Ekind::EStruct(p, ts, p0)) => {
            let fs = *p0;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &BigInt::ZERO,
                append(
                    path_text(
                        (*tab).clone(),
                        crate::util::written_path_borrowed(&p.clone()),
                    ),
                    append(
                        turbofish((*tab).clone(), ts.clone()),
                        append(
                            identity::<List<u8>>(List::literal(b" ")),
                            braces(comma_join(mapa(
                                ({
                                    let tab_cap = (*tab).clone();
                                    Rc::new(move |a: (u64, List<u8>)| -> List<u8> {
                                        {
                                            let (n, s) = a.clone();
                                            append(
                                                name_text(tab_cap.clone(), n),
                                                append(
                                                    identity::<List<u8>>(List::literal(b": ")),
                                                    s.clone(),
                                                ),
                                            )
                                        }
                                    })
                                })
                                    as Rc<dyn Fn((u64, List<u8>)) -> List<u8>>,
                                mapa(
                                    ({
                                        let tab_cap = (*tab).clone();
                                        Rc::new(move |a: (u64, Expr)| -> (u64, List<u8>) {
                                            map_prod(
                                                Rc::new(move |aa: u64| -> u64 { id(aa) })
                                                    as Rc<dyn Fn(u64) -> u64>,
                                                ({
                                                    let tab_capa = tab_cap.clone();
                                                    Rc::new(move |aa: Expr| -> List<u8> {
                                                        expression_text(
                                                            tab_capa.clone(),
                                                            BigInt::ZERO,
                                                            aa.clone(),
                                                        )
                                                    })
                                                })
                                                    as Rc<dyn Fn(Expr) -> List<u8>>,
                                                a.clone(),
                                            )
                                        })
                                    })
                                        as Rc<dyn Fn((u64, Expr)) -> (u64, List<u8>)>,
                                    fs.clone(),
                                ),
                            ))),
                        ),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::EField(p0, f)) => {
            let e = *p0;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &postfix_precedence(),
                append(
                    expression_text((*tab).clone(), postfix_precedence(), e.clone()),
                    append(
                        identity::<List<u8>>(List::literal(b".")),
                        crate::printer::member_text_borrowed(&(*tab).clone(), &f),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::EIndex(p0, p1)) => {
            let a = *p0;
            let i = *p1;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &postfix_precedence(),
                append(
                    expression_text((*tab).clone(), postfix_precedence(), a.clone()),
                    enclosure(
                        identity::<List<u8>>(List::literal(b"[")),
                        identity::<List<u8>>(List::literal(b"]")),
                        expression_text((*tab).clone(), BigInt::ZERO, i.clone()),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::EUnOp(op, p0)) => {
            let e = *p0;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &unary_precedence(),
                append(
                    crate::printer::unary_text_borrowed(&op),
                    expression_text((*tab).clone(), unary_precedence(), e.clone()),
                ),
            )
        }
        (tab, context_prec, Ekind::EBinOp(op, p0, p1)) => {
            let l = *p0;
            let r = *p1;
            {
                let (token, p) = crate::printer::write_operator_borrowed(&op);
                {
                    let protect_cast = (<Bop as Equal>::equal(op.clone(), Bop::OpLt)
                        || <Bop as Equal>::equal(op, Bop::OpShl))
                        && ends_in_cast(l.clone());
                    let lhs = expression_text(
                        (*tab).clone(),
                        if (protect_cast) {
                            suc(cast_precedence())
                        } else {
                            if (p.clone()
                                == (match (num_bigint::BigInt::from_bytes_be(
                                    num_bigint::Sign::Plus,
                                    &[4],
                                )
                                .clone())
                                {
                                    k => {
                                        if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                        } else {
                                            k
                                        }
                                    }
                                }))
                            {
                                suc(p.clone())
                            } else {
                                p.clone()
                            }
                        },
                        l.clone(),
                    );
                    parenthesize(
                        context_prec,
                        p.clone(),
                        append(
                            lhs.clone(),
                            append(
                                identity::<List<u8>>(List::literal(b" ")),
                                append(
                                    token.clone(),
                                    append(
                                        identity::<List<u8>>(List::literal(b" ")),
                                        expression_text((*tab).clone(), suc(p), r.clone()),
                                    ),
                                ),
                            ),
                        ),
                    )
                }
            }
        }
        (tab, context_prec, Ekind::ECast(p0, t)) => {
            let e = *p0;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &cast_precedence(),
                append(
                    expression_text((*tab).clone(), cast_precedence(), e.clone()),
                    append(
                        identity::<List<u8>>(List::literal(b" as ")),
                        crate::printer::type_text_borrowed(&(*tab).clone(), t.clone()),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::EBorrow(m, p0)) => {
            let e = *p0;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &unary_precedence(),
                append(
                    identity::<List<u8>>(List::literal(b"&")),
                    append(
                        crate::printer::mut_text_borrowed(&m),
                        expression_text((*tab).clone(), suc(unary_precedence()), e.clone()),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::ECall(p0, ts, p1)) => {
            let e = *p0;
            let args = *p1;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &postfix_precedence(),
                append(
                    match (e.clone()) {
                        Expr::Expr(p0, _) => match (*p0) {
                            Ekind::ELit(_) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EVar(_) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EPath(_, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EAssocPath(_, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::ETuple(_) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EArray(_) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::ECtor(_, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EStruct(_, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EField(_, p1a) => match (p1a) {
                                Member::NamedField(_) => {
                                    parens(expression_text((*tab).clone(), BigInt::ZERO, e.clone()))
                                }
                                Member::TupleIdx(_) => {
                                    expression_text((*tab).clone(), postfix_precedence(), e.clone())
                                }
                                _ => panic!("non-exhaustive match"),
                            },
                            Ekind::EIndex(_, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EUnOp(_, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EBinOp(_, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::ECast(_, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EBorrow(_, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::ECall(_, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EMethod(_, _, _, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::ETraitCall(_, _, _, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EIdentity(_, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EBoxNew(_, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::ERcNew(_, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EPanic(_) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EClosure(_, _, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EBlock(_) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EIf(_, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EIfLet(_, _, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EIfLetChain(_, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EMatch(_, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::ELoop(_) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EWhile(_, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EAssign(_, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            Ekind::EAssignOp(_, _, _) => {
                                expression_text((*tab).clone(), postfix_precedence(), e.clone())
                            }
                            _ => panic!("non-exhaustive match"),
                        },
                        _ => panic!("non-exhaustive match"),
                    },
                    append(
                        turbofish((*tab).clone(), ts.clone()),
                        parens(comma_join(mapa(
                            ({
                                let tab_cap = (*tab).clone();
                                Rc::new(move |a: Expr| -> List<u8> {
                                    expression_text(tab_cap.clone(), BigInt::ZERO, a.clone())
                                })
                            }) as Rc<dyn Fn(Expr) -> List<u8>>,
                            args.clone(),
                        ))),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::EMethod(p0, s, ts, p1, _)) => {
            let e = *p0;
            let args = *p1;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &postfix_precedence(),
                append(
                    expression_text((*tab).clone(), postfix_precedence(), e.clone()),
                    append(
                        identity::<List<u8>>(List::literal(b".")),
                        append(
                            name_text((*tab).clone(), s),
                            append(
                                turbofish((*tab).clone(), ts.clone()),
                                parens(comma_join(mapa(
                                    ({
                                        let tab_cap = (*tab).clone();
                                        Rc::new(move |a: Expr| -> List<u8> {
                                            expression_text(
                                                tab_cap.clone(),
                                                BigInt::ZERO,
                                                a.clone(),
                                            )
                                        })
                                    })
                                        as Rc<dyn Fn(Expr) -> List<u8>>,
                                    args.clone(),
                                ))),
                            ),
                        ),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::ETraitCall(tr, t, s, ts, p0)) => {
            let args = *p0;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &postfix_precedence(),
                append(
                    enclosure(
                        identity::<List<u8>>(List::literal(b"<")),
                        identity::<List<u8>>(List::literal(b">")),
                        append(
                            crate::printer::type_text_borrowed(&(*tab).clone(), t.clone()),
                            append(
                                identity::<List<u8>>(List::literal(b" as ")),
                                path_text((*tab).clone(), tr.clone()),
                            ),
                        ),
                    ),
                    append(
                        identity::<List<u8>>(List::literal(b"::")),
                        append(
                            name_text((*tab).clone(), s),
                            append(
                                turbofish((*tab).clone(), ts.clone()),
                                parens(comma_join(mapa(
                                    ({
                                        let tab_cap = (*tab).clone();
                                        Rc::new(move |a: Expr| -> List<u8> {
                                            expression_text(
                                                tab_cap.clone(),
                                                BigInt::ZERO,
                                                a.clone(),
                                            )
                                        })
                                    })
                                        as Rc<dyn Fn(Expr) -> List<u8>>,
                                    args.clone(),
                                ))),
                            ),
                        ),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::EIdentity(p, ts, p0)) => {
            let e = *p0;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &postfix_precedence(),
                append(
                    path_text((*tab).clone(), p.clone()),
                    append(
                        turbofish((*tab).clone(), ts.clone()),
                        parens(expression_text((*tab).clone(), BigInt::ZERO, e.clone())),
                    ),
                ),
            )
        }
        (tab, _, Ekind::EBoxNew(p, p0)) => {
            let e = *p0;
            append(
                match (p.clone()) {
                    Option::<List<u64>>::None => {
                        identity::<List<u8>>(List::literal(b"::std::boxed::Box::new"))
                    }
                    Option::Some(a) => path_text((*tab).clone(), a.clone()),
                    _ => panic!("non-exhaustive match"),
                },
                parens(expression_text((*tab).clone(), BigInt::ZERO, e.clone())),
            )
        }
        (tab, _, Ekind::ERcNew(p, p0)) => {
            let e = *p0;
            append(
                match (p.clone()) {
                    Option::<List<u64>>::None => {
                        identity::<List<u8>>(List::literal(b"::std::rc::Rc::new"))
                    }
                    Option::Some(a) => path_text((*tab).clone(), a.clone()),
                    _ => panic!("non-exhaustive match"),
                },
                parens(expression_text((*tab).clone(), BigInt::ZERO, e.clone())),
            )
        }
        (_, _, Ekind::EPanic(msg)) => append(
            identity::<List<u8>>(List::literal(b"panic!")),
            parens(optional_text(
                identity::<List<u8>>(List::nil()),
                Rc::new(move |a: MacroStringLiteral| -> List<u8> {
                    (*comp(
                        Rc::new(move |aa: List<u8>| -> List<u8> { source_chars(aa.clone()) })
                            as Rc<dyn Fn(List<u8>) -> List<u8>>,
                        Rc::new(move |aa: MacroStringLiteral| -> List<u8> {
                            crate::util::macro_literal_spelling_borrowed(&aa.clone())
                        }) as Rc<dyn Fn(MacroStringLiteral) -> List<u8>>,
                    ))(a.clone())
                }) as Rc<dyn Fn(MacroStringLiteral) -> List<u8>>,
                msg.clone(),
            )),
        ),
        (tab, context_prec, Ekind::EClosure(moved, args, ret, p0)) => {
            let body = *p0;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &BigInt::ZERO,
                append(
                    if (moved) {
                        identity::<List<u8>>(List::literal(b"move "))
                    } else {
                        identity::<List<u8>>(List::nil())
                    },
                    append(
                        identity::<List<u8>>(List::literal(b"|")),
                        append(
                            comma_join(mapa(
                                ({
                                    let tab_cap = (*tab).clone();
                                    Rc::new(move |a: (Pat, Option<Ty>)| -> List<u8> {
                                        {
                                            let (p, t) = a.clone();
                                            append(
                                                crate::printer::pattern_text_in_borrowed(
                                                    &tab_cap.clone(),
                                                    true,
                                                    p.clone(),
                                                ),
                                                optional_text(
                                                    identity::<List<u8>>(List::literal(b": ")),
                                                    ({
                                                        let tab_capa = tab_cap.clone();
                                                        Rc::new(move |aa: Ty| -> List<u8> {
                                                            crate::printer::type_text_borrowed(
                                                                &tab_capa.clone(),
                                                                aa.clone(),
                                                            )
                                                        })
                                                    })
                                                        as Rc<dyn Fn(Ty) -> List<u8>>,
                                                    t.clone(),
                                                ),
                                            )
                                        }
                                    })
                                })
                                    as Rc<dyn Fn((Pat, Option<Ty>)) -> List<u8>>,
                                args.clone(),
                            )),
                            append(
                                identity::<List<u8>>(List::literal(b"|")),
                                append(
                                    optional_text(
                                        identity::<List<u8>>(List::literal(b" -> ")),
                                        ({
                                            let tab_cap = (*tab).clone();
                                            Rc::new(move |a: Ty| -> List<u8> {
                                                crate::printer::type_text_borrowed(
                                                    &tab_cap.clone(),
                                                    a.clone(),
                                                )
                                            })
                                        })
                                            as Rc<dyn Fn(Ty) -> List<u8>>,
                                        ret.clone(),
                                    ),
                                    append(
                                        identity::<List<u8>>(List::literal(b" ")),
                                        expression_text((*tab).clone(), BigInt::ZERO, body.clone()),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::EBlock(p0)) => {
            let b = *p0;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &BigInt::ZERO,
                block_text((*tab).clone(), b.clone()),
            )
        }
        (tab, context_prec, Ekind::EIf(p0, p1, p2)) => {
            let c = *p0;
            let yes = *p1;
            let alt = *p2;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &BigInt::ZERO,
                append(
                    identity::<List<u8>>(List::literal(b"if ")),
                    append(
                        parens(expression_text((*tab).clone(), BigInt::ZERO, c.clone())),
                        append(
                            identity::<List<u8>>(List::literal(b" ")),
                            append(
                                block_text((*tab).clone(), yes.clone()),
                                else_text(
                                    alt.clone(),
                                    crate::runtime::Option::map_option_borrowed(
                                        ({
                                            let tab_cap = (*tab).clone();
                                            Rc::new(move |a: Expr| -> List<u8> {
                                                expression_text(
                                                    tab_cap.clone(),
                                                    BigInt::ZERO,
                                                    a.clone(),
                                                )
                                            })
                                        })
                                            as Rc<dyn Fn(Expr) -> List<u8>>,
                                        &alt.clone(),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::EIfLet(p, p0, p1, p2)) => {
            let e = *p0;
            let yes = *p1;
            let alt = *p2;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &BigInt::ZERO,
                append(
                    identity::<List<u8>>(List::literal(b"if let ")),
                    append(
                        pattern_text((*tab).clone(), p.clone()),
                        append(
                            identity::<List<u8>>(List::literal(b" = ")),
                            append(
                                parens(expression_text((*tab).clone(), BigInt::ZERO, e.clone())),
                                append(
                                    identity::<List<u8>>(List::literal(b" ")),
                                    append(
                                        block_text((*tab).clone(), yes.clone()),
                                        else_text(
                                            alt.clone(),
                                            crate::runtime::Option::map_option_borrowed(
                                                ({
                                                    let tab_cap = (*tab).clone();
                                                    Rc::new(move |a: Expr| -> List<u8> {
                                                        expression_text(
                                                            tab_cap.clone(),
                                                            BigInt::ZERO,
                                                            a.clone(),
                                                        )
                                                    })
                                                })
                                                    as Rc<dyn Fn(Expr) -> List<u8>>,
                                                &alt.clone(),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::EIfLetChain(p0, p1, p2)) => {
            let cs = *p0;
            let yes = *p1;
            let alt = *p2;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &BigInt::ZERO,
                append(
                    identity::<List<u8>>(List::literal(b"if ")),
                    append(
                        text_join(
                            identity::<List<u8>>(List::literal(b" && ")),
                            mapa(
                                ({
                                    let tab_cap = (*tab).clone();
                                    Rc::new(move |a: (Option<Pat>, List<u8>)| -> List<u8> {
                                        if_clause_text(tab_cap.clone(), a.clone())
                                    })
                                })
                                    as Rc<dyn Fn((Option<Pat>, List<u8>)) -> List<u8>>,
                                mapa(
                                    ({
                                        let tab_cap = (*tab).clone();
                                        Rc::new(move |a: (Option<Pat>, Expr)| -> (Option<Pat>,
                          List<u8>) {
                          map_prod(Rc::new(move |aa: Option<Pat>| -> Option<Pat> {
                                id(aa.clone())
                              }) as Rc<dyn Fn(Option<Pat>) -> Option<Pat>>, ({
                                let tab_capa = tab_cap.clone();
                                Rc::new(move |aa: Expr| -> List<u8> {
                                    expression_text(tab_capa.clone(), BigInt::ZERO, aa.clone())
                                  })
                              }) as Rc<dyn Fn(Expr) -> List<u8>>, a.clone())
                        })
                                    })
                                        as Rc<
                                            dyn Fn((Option<Pat>, Expr)) -> (Option<Pat>, List<u8>),
                                        >,
                                    cs.clone(),
                                ),
                            ),
                        ),
                        append(
                            identity::<List<u8>>(List::literal(b" ")),
                            append(
                                block_text((*tab).clone(), yes.clone()),
                                else_text(
                                    alt.clone(),
                                    crate::runtime::Option::map_option_borrowed(
                                        ({
                                            let tab_cap = (*tab).clone();
                                            Rc::new(move |a: Expr| -> List<u8> {
                                                expression_text(
                                                    tab_cap.clone(),
                                                    BigInt::ZERO,
                                                    a.clone(),
                                                )
                                            })
                                        })
                                            as Rc<dyn Fn(Expr) -> List<u8>>,
                                        &alt.clone(),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::EMatch(p0, p1)) => {
            let e = *p0;
            let arms = *p1;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &BigInt::ZERO,
                append(
                    identity::<List<u8>>(List::literal(b"match ")),
                    append(
                        parens(expression_text((*tab).clone(), BigInt::ZERO, e.clone())),
                        append(
                            identity::<List<u8>>(List::literal(b" ")),
                            braces(comma_join(mapa(
                                ({
                                    let tab_cap = (*tab).clone();
                                    Rc::new(move |a: Arm| -> List<u8> {
                                        arm_text(tab_cap.clone(), a.clone())
                                    })
                                }) as Rc<dyn Fn(Arm) -> List<u8>>,
                                arms.clone(),
                            ))),
                        ),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::ELoop(p0)) => {
            let b = *p0;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &BigInt::ZERO,
                append(
                    identity::<List<u8>>(List::literal(b"loop ")),
                    block_text((*tab).clone(), b.clone()),
                ),
            )
        }
        (tab, context_prec, Ekind::EWhile(p0, p1)) => {
            let c = *p0;
            let b = *p1;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &BigInt::ZERO,
                append(
                    identity::<List<u8>>(List::literal(b"while ")),
                    append(
                        parens(expression_text((*tab).clone(), BigInt::ZERO, c.clone())),
                        append(
                            identity::<List<u8>>(List::literal(b" ")),
                            block_text((*tab).clone(), b.clone()),
                        ),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::EAssign(p0, p1)) => {
            let l = *p0;
            let r = *p1;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &<BigInt as One>::one(),
                append(
                    expression_text(
                        (*tab).clone(),
                        match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2])
                            .clone())
                        {
                            k => {
                                if (k <= BigInt::ZERO) {
                                    BigInt::ZERO
                                } else {
                                    k
                                }
                            }
                        },
                        l.clone(),
                    ),
                    append(
                        identity::<List<u8>>(List::literal(b" = ")),
                        expression_text((*tab).clone(), <BigInt as One>::one(), r.clone()),
                    ),
                ),
            )
        }
        (tab, context_prec, Ekind::EAssignOp(op, p0, p1)) => {
            let l = *p0;
            let r = *p1;
            crate::printer::parenthesize_borrowed(
                &context_prec,
                &<BigInt as One>::one(),
                append(
                    expression_text(
                        (*tab).clone(),
                        match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2])
                            .clone())
                        {
                            k => {
                                if (k <= BigInt::ZERO) {
                                    BigInt::ZERO
                                } else {
                                    k
                                }
                            }
                        },
                        l.clone(),
                    ),
                    append(
                        identity::<List<u8>>(List::literal(b" ")),
                        append(
                            crate::runtime::Product_Type::fst_borrowed(
                                &crate::printer::write_operator_borrowed(&op),
                            ),
                            append(
                                identity::<List<u8>>(List::literal(b"= ")),
                                expression_text((*tab).clone(), <BigInt as One>::one(), r.clone()),
                            ),
                        ),
                    ),
                ),
            )
        }
    }
}

pub fn expression_text(tab: Symtab, context_prec: BigInt, x2: Expr) -> List<u8> {
    {
        let (tab, context_prec, Expr::Expr(p0, _)) = (tab, context_prec, x2);
        {
            let k = *p0;
            crate::printer::expression_kind_text_borrowed(&tab.clone(), context_prec, k.clone())
        }
    }
}

pub fn statement_text(tab: Symtab, x1: Stmt) -> List<u8> {
    crate::printer::statement_text_borrowed(&tab, x1)
}

pub(crate) fn statement_text_borrowed(tab: &Symtab, x1: Stmt) -> List<u8> {
    match ((tab, x1)) {
        (tab, Stmt::SLet(p, t, p0)) => {
            let init = *p0;
            append(
                identity::<List<u8>>(List::literal(b"let ")),
                append(
                    crate::printer::pattern_text_in_borrowed(&(*tab).clone(), true, p.clone()),
                    append(
                        optional_text(
                            identity::<List<u8>>(List::literal(b": ")),
                            ({
                                let tab_cap = (*tab).clone();
                                Rc::new(move |a: Ty| -> List<u8> {
                                    crate::printer::type_text_borrowed(&tab_cap.clone(), a.clone())
                                })
                            }) as Rc<dyn Fn(Ty) -> List<u8>>,
                            t.clone(),
                        ),
                        append(
                            match (crate::runtime::Option::map_option_borrowed(
                                ({
                                    let tab_cap = (*tab).clone();
                                    Rc::new(move |a: Expr| -> List<u8> {
                                        expression_text(tab_cap.clone(), BigInt::ZERO, a.clone())
                                    })
                                }) as Rc<dyn Fn(Expr) -> List<u8>>,
                                &init.clone(),
                            )) {
                                Option::<List<u8>>::None => identity::<List<u8>>(List::nil()),
                                Option::Some(a) => {
                                    append(identity::<List<u8>>(List::literal(b" = ")), a.clone())
                                }
                                _ => panic!("non-exhaustive match"),
                            },
                            identity::<List<u8>>(List::literal(b";")),
                        ),
                    ),
                ),
            )
        }
        (tab, Stmt::SExpr(p0, semi)) => {
            let e = *p0;
            append(
                expression_text((*tab).clone(), BigInt::ZERO, e.clone()),
                if (semi) {
                    identity::<List<u8>>(List::literal(b";"))
                } else {
                    identity::<List<u8>>(List::nil())
                },
            )
        }
        (tab, Stmt::SReturn(p0)) => {
            let e = *p0;
            append(
                identity::<List<u8>>(List::literal(b"return")),
                append(
                    match (crate::runtime::Option::map_option_borrowed(
                        ({
                            let tab_cap = (*tab).clone();
                            Rc::new(move |a: Expr| -> List<u8> {
                                expression_text(tab_cap.clone(), BigInt::ZERO, a.clone())
                            })
                        }) as Rc<dyn Fn(Expr) -> List<u8>>,
                        &e.clone(),
                    )) {
                        Option::<List<u8>>::None => identity::<List<u8>>(List::nil()),
                        Option::Some(a) => {
                            append(identity::<List<u8>>(List::literal(b" ")), a.clone())
                        }
                        _ => panic!("non-exhaustive match"),
                    },
                    identity::<List<u8>>(List::literal(b";")),
                ),
            )
        }
        (_, Stmt::SBreak) => identity::<List<u8>>(List::literal(b"break;")),
        (_, Stmt::SContinue) => identity::<List<u8>>(List::literal(b"continue;")),
        (tab, Stmt::SLocalFn(p0)) => {
            let f = *p0;
            function_text((*tab).clone(), f.clone())
        }
    }
}

pub fn block_text(tab: Symtab, x1: Blk) -> List<u8> {
    {
        let (tab, Blk::Body(p0, p1)) = (tab, x1);
        {
            let ss = *p0;
            let tail = *p1;
            braces(text_join(
                identity::<List<u8>>(List::literal(b" ")),
                append(
                    mapa(
                        ({
                            let tab_cap = tab.clone();
                            Rc::new(move |a: Stmt| -> List<u8> {
                                crate::printer::statement_text_borrowed(&tab_cap.clone(), a.clone())
                            })
                        }) as Rc<dyn Fn(Stmt) -> List<u8>>,
                        ss.clone(),
                    ),
                    match (crate::runtime::Option::map_option_borrowed(
                        ({
                            let tab_cap = tab.clone();
                            Rc::new(move |a: Expr| -> List<u8> {
                                expression_text(tab_cap.clone(), BigInt::ZERO, a.clone())
                            })
                        }) as Rc<dyn Fn(Expr) -> List<u8>>,
                        &tail.clone(),
                    )) {
                        Option::<List<u8>>::None => identity::<List<List<u8>>>(List::nil()),
                        Option::Some(x) => identity::<List<List<u8>>>(List::cons(
                            x.clone(),
                            identity::<List<List<u8>>>(List::nil()),
                        )),
                        _ => panic!("non-exhaustive match"),
                    },
                ),
            ))
        }
    }
}

pub fn function_text(tab: Symtab, x1: FnDecl) -> List<u8> {
    {
        let (tab, FnDecl::FnDecl(attrs, v, siga, p0)) = (tab, x1);
        {
            let b = *p0;
            append(
                maps(
                    Rc::new(move |a: Attr| -> List<u8> {
                        crate::printer::attr_text_borrowed(&a.clone())
                    }) as Rc<dyn Fn(Attr) -> List<u8>>,
                    attrs.clone(),
                ),
                append(
                    crate::printer::vis_text_borrowed(&v),
                    append(
                        signature_text(tab.clone(), siga.clone()),
                        append(
                            identity::<List<u8>>(List::literal(b" ")),
                            block_text(tab.clone(), b.clone()),
                        ),
                    ),
                ),
            )
        }
    }
}

pub fn use_text(tab: Symtab, x1: UseTree) -> List<u8> {
    crate::printer::use_text_borrowed(&tab, x1)
}

pub(crate) fn use_text_borrowed(tab: &Symtab, x1: UseTree) -> List<u8> {
    match ((tab, x1)) {
        (tab, UseTree::UName(n)) => name_text((*tab).clone(), n),
        (tab, UseTree::URename(n, alias)) => append(
            name_text((*tab).clone(), n),
            append(
                identity::<List<u8>>(List::literal(b" as ")),
                name_text((*tab).clone(), alias),
            ),
        ),
        (_, UseTree::UGlob) => identity::<List<u8>>(List::literal(b"*")),
        (tab, UseTree::UPath(n, p0)) => {
            let next = *p0;
            append(
                name_text((*tab).clone(), n),
                append(
                    identity::<List<u8>>(List::literal(b"::")),
                    crate::printer::use_text_borrowed(&(*tab).clone(), next.clone()),
                ),
            )
        }
        (tab, UseTree::UGroup(p0)) => {
            let xs = *p0;
            braces(comma_join(mapa(
                ({
                    let tab_cap = (*tab).clone();
                    Rc::new(move |a: UseTree| -> List<u8> {
                        crate::printer::use_text_borrowed(&tab_cap.clone(), a)
                    })
                }) as Rc<dyn Fn(UseTree) -> List<u8>>,
                xs.clone(),
            )))
        }
    }
}

pub fn fields_text(tab: Symtab, x1: Fields) -> List<u8> {
    crate::printer::fields_text_borrowed(&tab, &x1)
}

pub(crate) fn fields_text_borrowed(tab: &Symtab, x1: &Fields) -> List<u8> {
    match ((tab, x1)) {
        (_, Fields::FUnit) => identity::<List<u8>>(List::nil()),
        (tab, Fields::FTuple(fs)) => parens(comma_join(mapa(
            ({
                let tab_cap = (*tab).clone();
                Rc::new(move |a: (Vis, Ty)| -> List<u8> {
                    {
                        let (v, t) = a.clone();
                        append(
                            crate::printer::vis_text_borrowed(&v),
                            crate::printer::type_text_borrowed(&tab_cap.clone(), t.clone()),
                        )
                    }
                })
            }) as Rc<dyn Fn((Vis, Ty)) -> List<u8>>,
            (*fs).clone(),
        ))),
        (tab, Fields::FNamed(fs)) => append(
            identity::<List<u8>>(List::literal(b" ")),
            braces(comma_join(mapa(
                ({
                    let tab_cap = (*tab).clone();
                    Rc::new(move |a: (Vis, (u64, Ty))| -> List<u8> {
                        {
                            let (v, (n, t)) = a.clone();
                            append(
                                crate::printer::vis_text_borrowed(&v),
                                append(
                                    name_text(tab_cap.clone(), n),
                                    append(
                                        identity::<List<u8>>(List::literal(b": ")),
                                        crate::printer::type_text_borrowed(
                                            &tab_cap.clone(),
                                            t.clone(),
                                        ),
                                    ),
                                ),
                            )
                        }
                    })
                }) as Rc<dyn Fn((Vis, (u64, Ty))) -> List<u8>>,
                (*fs).clone(),
            ))),
        ),
    }
}

pub fn item_text(tab: Symtab, x1: Item) -> List<u8> {
    crate::printer::item_text_borrowed(&tab, x1)
}

pub(crate) fn item_text_borrowed(tab: &Symtab, x1: Item) -> List<u8> {
    match ((tab, x1)) {
        (tab, Item::IFn(f)) => function_text((*tab).clone(), f.clone()),
        (tab, Item::IStruct(attrs, v, n, gs, ws, fields)) => append(
            maps(
                Rc::new(move |a: Attr| -> List<u8> {
                    crate::printer::attr_text_borrowed(&a.clone())
                }) as Rc<dyn Fn(Attr) -> List<u8>>,
                attrs.clone(),
            ),
            append(
                crate::printer::vis_text_borrowed(&v),
                append(
                    identity::<List<u8>>(List::literal(b"struct ")),
                    append(
                        name_text((*tab).clone(), n),
                        append(
                            angles(mapa(
                                ({
                                    let tab_cap = (*tab).clone();
                                    Rc::new(move |a: Gparam| -> List<u8> {
                                        crate::printer::gparam_text_borrowed(
                                            &tab_cap.clone(),
                                            &a.clone(),
                                        )
                                    })
                                })
                                    as Rc<dyn Fn(Gparam) -> List<u8>>,
                                gs.clone(),
                            )),
                            match (fields.clone()) {
                                Fields::FUnit => append(
                                    crate::printer::fields_text_borrowed(
                                        &(*tab).clone(),
                                        &fields.clone(),
                                    ),
                                    append(
                                        where_text((*tab).clone(), ws.clone()),
                                        identity::<List<u8>>(List::literal(b";")),
                                    ),
                                ),
                                Fields::FTuple(_) => append(
                                    crate::printer::fields_text_borrowed(
                                        &(*tab).clone(),
                                        &fields.clone(),
                                    ),
                                    append(
                                        where_text((*tab).clone(), ws.clone()),
                                        identity::<List<u8>>(List::literal(b";")),
                                    ),
                                ),
                                Fields::FNamed(_) => append(
                                    where_text((*tab).clone(), ws.clone()),
                                    crate::printer::fields_text_borrowed(
                                        &(*tab).clone(),
                                        &fields.clone(),
                                    ),
                                ),
                            },
                        ),
                    ),
                ),
            ),
        ),
        (tab, Item::IEnum(attrs, v, n, gs, ws, variants)) => append(
            maps(
                Rc::new(move |a: Attr| -> List<u8> {
                    crate::printer::attr_text_borrowed(&a.clone())
                }) as Rc<dyn Fn(Attr) -> List<u8>>,
                attrs.clone(),
            ),
            append(
                crate::printer::vis_text_borrowed(&v),
                append(
                    identity::<List<u8>>(List::literal(b"enum ")),
                    append(
                        name_text((*tab).clone(), n),
                        append(
                            angles(mapa(
                                ({
                                    let tab_cap = (*tab).clone();
                                    Rc::new(move |a: Gparam| -> List<u8> {
                                        crate::printer::gparam_text_borrowed(
                                            &tab_cap.clone(),
                                            &a.clone(),
                                        )
                                    })
                                })
                                    as Rc<dyn Fn(Gparam) -> List<u8>>,
                                gs.clone(),
                            )),
                            append(
                                where_text((*tab).clone(), ws.clone()),
                                append(
                                    identity::<List<u8>>(List::literal(b" ")),
                                    braces(comma_join(mapa(
                                        ({
                                            let tab_cap = (*tab).clone();
                                            Rc::new(move |a: (u64, Fields)| -> List<u8> {
                                                {
                                                    let (na, fs) = a.clone();
                                                    append(
                                                        name_text(tab_cap.clone(), na),
                                                        crate::printer::fields_text_borrowed(
                                                            &tab_cap.clone(),
                                                            &fs.clone(),
                                                        ),
                                                    )
                                                }
                                            })
                                        })
                                            as Rc<dyn Fn((u64, Fields)) -> List<u8>>,
                                        variants.clone(),
                                    ))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        (tab, Item::ITrait(attrs, v, tr, gs, bounds, ws, sigs)) => append(
            maps(
                Rc::new(move |a: Attr| -> List<u8> {
                    crate::printer::attr_text_borrowed(&a.clone())
                }) as Rc<dyn Fn(Attr) -> List<u8>>,
                attrs.clone(),
            ),
            append(
                crate::printer::vis_text_borrowed(&v),
                append(
                    identity::<List<u8>>(List::literal(b"trait ")),
                    append(
                        path_text((*tab).clone(), tr.clone()),
                        append(
                            angles(mapa(
                                ({
                                    let tab_cap = (*tab).clone();
                                    Rc::new(move |a: Gparam| -> List<u8> {
                                        crate::printer::gparam_text_borrowed(
                                            &tab_cap.clone(),
                                            &a.clone(),
                                        )
                                    })
                                })
                                    as Rc<dyn Fn(Gparam) -> List<u8>>,
                                gs.clone(),
                            )),
                            append(
                                if (null(bounds.clone())) {
                                    identity::<List<u8>>(List::nil())
                                } else {
                                    append(
                                        identity::<List<u8>>(List::literal(b": ")),
                                        bounds_text((*tab).clone(), bounds.clone()),
                                    )
                                },
                                append(
                                    where_text((*tab).clone(), ws.clone()),
                                    append(
                                        identity::<List<u8>>(List::literal(b" ")),
                                        braces(text_join(
                                            identity::<List<u8>>(List::literal(b" ")),
                                            mapa(
                                                ({
                                                    let tab_cap = (*tab).clone();
                                                    Rc::new(move |s: FnSig| -> List<u8> {
                                                        append(
                                                            signature_text(
                                                                tab_cap.clone(),
                                                                s.clone(),
                                                            ),
                                                            identity::<List<u8>>(List::literal(
                                                                b";",
                                                            )),
                                                        )
                                                    })
                                                })
                                                    as Rc<dyn Fn(FnSig) -> List<u8>>,
                                                sigs.clone(),
                                            ),
                                        )),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        (tab, Item::IImpl(attrs, gs, tr, t, ws, fns)) => append(
            maps(
                Rc::new(move |a: Attr| -> List<u8> {
                    crate::printer::attr_text_borrowed(&a.clone())
                }) as Rc<dyn Fn(Attr) -> List<u8>>,
                attrs.clone(),
            ),
            append(
                identity::<List<u8>>(List::literal(b"impl")),
                append(
                    angles(mapa(
                        ({
                            let tab_cap = (*tab).clone();
                            Rc::new(move |a: Gparam| -> List<u8> {
                                crate::printer::gparam_text_borrowed(&tab_cap.clone(), &a.clone())
                            })
                        }) as Rc<dyn Fn(Gparam) -> List<u8>>,
                        gs.clone(),
                    )),
                    append(
                        identity::<List<u8>>(List::literal(b" ")),
                        append(
                            match (tr.clone()) {
                                Option::<List<u64>>::None => identity::<List<u8>>(List::nil()),
                                Option::Some(p) => append(
                                    path_text((*tab).clone(), p.clone()),
                                    identity::<List<u8>>(List::literal(b" for ")),
                                ),
                                _ => panic!("non-exhaustive match"),
                            },
                            append(
                                crate::printer::type_text_borrowed(&(*tab).clone(), t.clone()),
                                append(
                                    where_text((*tab).clone(), ws.clone()),
                                    append(
                                        identity::<List<u8>>(List::literal(b" ")),
                                        braces(text_join(
                                            newline(),
                                            mapa(
                                                ({
                                                    let tab_cap = (*tab).clone();
                                                    Rc::new(move |a: FnDecl| -> List<u8> {
                                                        function_text(tab_cap.clone(), a.clone())
                                                    })
                                                })
                                                    as Rc<dyn Fn(FnDecl) -> List<u8>>,
                                                fns.clone(),
                                            ),
                                        )),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        (tab, Item::IAlias(v, n, gs, ws, t)) => append(
            crate::printer::vis_text_borrowed(&v),
            append(
                identity::<List<u8>>(List::literal(b"type ")),
                append(
                    name_text((*tab).clone(), n),
                    append(
                        angles(mapa(
                            ({
                                let tab_cap = (*tab).clone();
                                Rc::new(move |a: Gparam| -> List<u8> {
                                    crate::printer::gparam_text_borrowed(
                                        &tab_cap.clone(),
                                        &a.clone(),
                                    )
                                })
                            }) as Rc<dyn Fn(Gparam) -> List<u8>>,
                            gs.clone(),
                        )),
                        append(
                            where_text((*tab).clone(), ws.clone()),
                            append(
                                identity::<List<u8>>(List::literal(b" = ")),
                                append(
                                    crate::printer::type_text_borrowed(&(*tab).clone(), t.clone()),
                                    identity::<List<u8>>(List::literal(b";")),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        (tab, Item::IConst(v, n, t, e)) => append(
            crate::printer::vis_text_borrowed(&v),
            append(
                identity::<List<u8>>(List::literal(b"const ")),
                append(
                    name_text((*tab).clone(), n),
                    append(
                        identity::<List<u8>>(List::literal(b": ")),
                        append(
                            crate::printer::type_text_borrowed(&(*tab).clone(), t.clone()),
                            append(
                                identity::<List<u8>>(List::literal(b" = ")),
                                append(
                                    expression_text((*tab).clone(), BigInt::ZERO, e.clone()),
                                    identity::<List<u8>>(List::literal(b";")),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        (tab, Item::IUse(v, tree)) => append(
            crate::printer::vis_text_borrowed(&v),
            append(
                identity::<List<u8>>(List::literal(b"use ")),
                append(
                    crate::printer::use_text_borrowed(&(*tab).clone(), tree),
                    identity::<List<u8>>(List::literal(b";")),
                ),
            ),
        ),
        (tab, Item::IMod(v, n, p0)) => {
            let xs = *p0;
            append(
                crate::printer::vis_text_borrowed(&v),
                append(
                    identity::<List<u8>>(List::literal(b"mod ")),
                    append(
                        name_text((*tab).clone(), n),
                        match (crate::runtime::Option::map_option_borrowed(
                            ({
                                let tab_cap = (*tab).clone();
                                Rc::new(move |a: List<Item>| -> List<List<u8>> {
                                    mapa(
                                        ({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: Item| -> List<u8> {
                                                crate::printer::item_text_borrowed(
                                                    &tab_capa.clone(),
                                                    aa.clone(),
                                                )
                                            })
                                        })
                                            as Rc<dyn Fn(Item) -> List<u8>>,
                                        a.clone(),
                                    )
                                })
                            })
                                as Rc<dyn Fn(List<Item>) -> List<List<u8>>>,
                            &xs.clone(),
                        )) {
                            Option::<List<List<u8>>>::None => {
                                identity::<List<u8>>(List::literal(b";"))
                            }
                            Option::Some(items) => append(
                                identity::<List<u8>>(List::literal(b" ")),
                                braces(text_join(newline(), items.clone())),
                            ),
                            _ => panic!("non-exhaustive match"),
                        },
                    ),
                ),
            )
        }
        (tab, Item::IAttributed(attrs, p0)) => {
            let i = *p0;
            append(
                maps(
                    Rc::new(move |a: Attr| -> List<u8> {
                        crate::printer::attr_text_borrowed(&a.clone())
                    }) as Rc<dyn Fn(Attr) -> List<u8>>,
                    attrs.clone(),
                ),
                crate::printer::item_text_borrowed(&(*tab).clone(), i.clone()),
            )
        }
        (tab, Item::IModuleLints(lints, p0)) => {
            let xs = *p0;
            text_join(
                append(newline(), newline()),
                append(
                    mapa(
                        Rc::new(move |spec: LintSettings| -> List<u8> {
                            append(
                                identity::<List<u8>>(List::literal(b"#![")),
                                append(
                                    lint_text(spec.clone()),
                                    identity::<List<u8>>(List::literal(b"]")),
                                ),
                            )
                        }) as Rc<dyn Fn(LintSettings) -> List<u8>>,
                        lints.clone(),
                    ),
                    mapa(
                        ({
                            let tab_cap = (*tab).clone();
                            Rc::new(move |a: Item| -> List<u8> {
                                crate::printer::item_text_borrowed(&tab_cap.clone(), a.clone())
                            })
                        }) as Rc<dyn Fn(Item) -> List<u8>>,
                        xs.clone(),
                    ),
                ),
            )
        }
    }
}

pub fn print_module(tab: Symtab, x1: Module) -> List<u8> {
    let (tab, Module::Module(_, xs)) = (tab, x1);
    source_bytes(append(
        text_join(
            append(newline(), newline()),
            mapa(
                ({
                    let tab_cap = tab.clone();
                    Rc::new(move |a: Item| -> List<u8> {
                        crate::printer::item_text_borrowed(&tab_cap.clone(), a.clone())
                    })
                }) as Rc<dyn Fn(Item) -> List<u8>>,
                xs.clone(),
            ),
        ),
        newline(),
    ))
}

pub fn print_crate(x0: Crate) -> List<(List<u64>, List<u8>)> {
    crate::printer::print_crate_borrowed(&x0)
}

pub(crate) fn print_crate_borrowed(x0: &Crate) -> List<(List<u64>, List<u8>)> {
    let Crate::Crate(tab, modules) = x0;
    mapa(
        ({
            let tab_cap = (*tab).clone();
            Rc::new(move |m: Module| -> (List<u64>, List<u8>) {
                {
                    let Module::Module(p, _) = m.clone();
                    (p.clone(), print_module(tab_cap.clone(), m.clone()))
                }
            })
        }) as Rc<dyn Fn(Module) -> (List<u64>, List<u8>)>,
        (*modules).clone(),
    )
}

pub fn operators() -> List<(List<u8>, (Bop, BigInt))> {
    identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
            b"||")), (Bop::OpOr, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
              &[2]).clone()) {
            k => if (k <= BigInt::ZERO) {
              BigInt::ZERO
            } else {
              k
            }
          })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                b"&&")), (Bop::OpAnd, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                  &[3]).clone()) {
                k => if (k <= BigInt::ZERO) {
                  BigInt::ZERO
                } else {
                  k
                }
              })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                    b"==")), (Bop::OpEq, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                      &[4]).clone()) {
                    k => if (k <= BigInt::ZERO) {
                      BigInt::ZERO
                    } else {
                      k
                    }
                  })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                        b"!=")), (Bop::OpNe, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                          &[4]).clone()) {
                        k => if (k <= BigInt::ZERO) {
                          BigInt::ZERO
                        } else {
                          k
                        }
                      })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                            b"<")), (Bop::OpLt, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                              &[4]).clone()) {
                            k => if (k <= BigInt::ZERO) {
                              BigInt::ZERO
                            } else {
                              k
                            }
                          })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                b"<=")), (Bop::OpLe, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                  &[4]).clone()) {
                                k => if (k <= BigInt::ZERO) {
                                  BigInt::ZERO
                                } else {
                                  k
                                }
                              })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                    b">")), (Bop::OpGt, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                      &[4]).clone()) {
                                    k => if (k <= BigInt::ZERO) {
                                      BigInt::ZERO
                                    } else {
                                      k
                                    }
                                  })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                        b">=")), (Bop::OpGe, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                          &[4]).clone()) {
                                        k => if (k <= BigInt::ZERO) {
                                          BigInt::ZERO
                                        } else {
                                          k
                                        }
                                      })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                            b"|")), (Bop::OpBitOr, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                            &[5]).clone()) {
                                            k => if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                            } else {
                                            k
                                            }
                                          })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                            b"^")), (Bop::OpBitXor, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                            &[6]).clone()) {
                                            k => if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                            } else {
                                            k
                                            }
                                            })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                            b"&")), (Bop::OpBitAnd, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                            &[7]).clone()) {
                                            k => if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                            } else {
                                            k
                                            }
                                            })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                            b"<<")), (Bop::OpShl, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                            &[8]).clone()) {
                                            k => if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                            } else {
                                            k
                                            }
                                            })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                            b">>")), (Bop::OpShr, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                            &[8]).clone()) {
                                            k => if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                            } else {
                                            k
                                            }
                                            })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                            b"+")), (Bop::OpAdd, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                            &[9]).clone()) {
                                            k => if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                            } else {
                                            k
                                            }
                                            })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                            b"-")), (Bop::OpSub, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                            &[9]).clone()) {
                                            k => if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                            } else {
                                            k
                                            }
                                            })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                            b"*")), (Bop::OpMul, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                            &[10]).clone()) {
                                            k => if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                            } else {
                                            k
                                            }
                                            })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                            b"/")), (Bop::OpDiv, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                            &[10]).clone()) {
                                            k => if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                            } else {
                                            k
                                            }
                                            })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::cons((identity::<List<u8>>(List::literal(
                                            b"%")), (Bop::OpRem, match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                            &[10]).clone()) {
                                            k => if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                            } else {
                                            k
                                            }
                                            })), identity::<List<(List<u8>, (Bop, BigInt))>>(List::nil())))))))))))))))))))))))))))))))))))))
}

pub fn read_operator(s: List<u8>) -> Option<(Bop, BigInt)> {
    map_of(operators(), s.clone())
}

pub fn write_operator(x0: Bop) -> (List<u8>, BigInt) {
    crate::printer::write_operator_borrowed(&x0)
}

pub(crate) fn write_operator_borrowed(x0: &Bop) -> (List<u8>, BigInt) {
    match (x0) {
        Bop::OpOr => (
            identity::<List<u8>>(List::literal(b"||")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpAnd => (
            identity::<List<u8>>(List::literal(b"&&")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[3]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpEq => (
            identity::<List<u8>>(List::literal(b"==")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpNe => (
            identity::<List<u8>>(List::literal(b"!=")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpLt => (
            identity::<List<u8>>(List::literal(b"<")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpLe => (
            identity::<List<u8>>(List::literal(b"<=")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpGt => (
            identity::<List<u8>>(List::literal(b">")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpGe => (
            identity::<List<u8>>(List::literal(b">=")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpBitOr => (
            identity::<List<u8>>(List::literal(b"|")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[5]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpBitXor => (
            identity::<List<u8>>(List::literal(b"^")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[6]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpBitAnd => (
            identity::<List<u8>>(List::literal(b"&")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[7]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpShl => (
            identity::<List<u8>>(List::literal(b"<<")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[8]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpShr => (
            identity::<List<u8>>(List::literal(b">>")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[8]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpAdd => (
            identity::<List<u8>>(List::literal(b"+")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[9]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpSub => (
            identity::<List<u8>>(List::literal(b"-")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[9]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpMul => (
            identity::<List<u8>>(List::literal(b"*")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpDiv => (
            identity::<List<u8>>(List::literal(b"/")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
        Bop::OpRem => (
            identity::<List<u8>>(List::literal(b"%")),
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
        ),
    }
}

pub fn cast_precedence() -> BigInt {
    match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[11]).clone()) {
        k => {
            if (k <= BigInt::ZERO) {
                BigInt::ZERO
            } else {
                k
            }
        }
    }
}

pub fn block_expression(x0: Expr) -> bool {
    {
        let Expr::Expr(p0, _) = x0;
        {
            let k = *p0;
            match (k.clone()) {
                Ekind::ELit(_) => false,
                Ekind::EVar(_) => false,
                Ekind::EPath(_, _) => false,
                Ekind::EAssocPath(_, _, _) => false,
                Ekind::ETuple(_) => false,
                Ekind::EArray(_) => false,
                Ekind::ECtor(_, _, _) => false,
                Ekind::EStruct(_, _, _) => false,
                Ekind::EField(_, _) => false,
                Ekind::EIndex(_, _) => false,
                Ekind::EUnOp(_, _) => false,
                Ekind::EBinOp(_, _, _) => false,
                Ekind::ECast(_, _) => false,
                Ekind::EBorrow(_, _) => false,
                Ekind::ECall(_, _, _) => false,
                Ekind::EMethod(_, _, _, _, _) => false,
                Ekind::ETraitCall(_, _, _, _, _) => false,
                Ekind::EIdentity(_, _, _) => false,
                Ekind::EBoxNew(_, _) => false,
                Ekind::ERcNew(_, _) => false,
                Ekind::EPanic(_) => false,
                Ekind::EClosure(_, _, _, _) => false,
                Ekind::EBlock(_) => true,
                Ekind::EIf(_, _, _) => true,
                Ekind::EIfLet(_, _, _, _) => true,
                Ekind::EIfLetChain(_, _, _) => true,
                Ekind::EMatch(_, _) => true,
                Ekind::ELoop(_) => true,
                Ekind::EWhile(_, _) => true,
                Ekind::EAssign(_, _) => false,
                Ekind::EAssignOp(_, _, _) => false,
                _ => panic!("non-exhaustive match"),
            }
        }
    }
}

pub fn unary_precedence() -> BigInt {
    match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[12]).clone()) {
        k => {
            if (k <= BigInt::ZERO) {
                BigInt::ZERO
            } else {
                k
            }
        }
    }
}

pub fn postfix_precedence() -> BigInt {
    match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[13]).clone()) {
        k => {
            if (k <= BigInt::ZERO) {
                BigInt::ZERO
            } else {
                k
            }
        }
    }
}
