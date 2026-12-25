use ::std::convert::identity;
use crate::Arith::Num;
use crate::Arith::One;
use crate::Arith::char_of_nat;
use crate::Arith::int_of_nat;
use crate::Arith::nat;
use crate::Arith::nat_of_char;
use crate::Arith::power;
use crate::Arith::suc;
use crate::Arith::uminus_int;
use crate::Bytes::List;
use crate::Euclidean_Rings::divide_nat;
use crate::Euclidean_Rings::modulo_nat;
use crate::Fun::comp;
use crate::Fun::id;
use crate::HOL::Equal;
use crate::HOL::eq;
use crate::List::append;
use crate::List::butlast;
use crate::List::drop;
use crate::List::drop_while;
use crate::List::filter;
use crate::List::fold;
use crate::List::foldl;
use crate::List::hd;
use crate::List::last;
use crate::List::list_all;
use crate::List::list_ex;
use crate::List::mapa;
use crate::List::maps;
use crate::List::member;
use crate::List::null;
use crate::List::replicate;
use crate::List::rev;
use crate::List::size_list;
use crate::List::take;
use crate::List::take_while;
use crate::List::tl;
use crate::Map::map_of;
use crate::Option::bind;
use crate::Option::is_none;
use crate::Option::map_option;
use crate::Product_Type::Unit;
use crate::Product_Type::apfst;
use crate::Product_Type::apsnd;
use crate::Product_Type::fst;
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
use crate::printer::block_expression;
use crate::printer::cast_precedence;
use crate::printer::postfix_precedence;
use crate::printer::read_operator;
use crate::printer::unary_precedence;
use crate::printer::write_operator;
use crate::util::equal_vis;
use crate::util::initial_symtab;
use crate::util::intern;
use crate::util::lookup_symbol;
use crate::util::spelling;
use crate::util::written_path;
use num_bigint::*;

use num_traits::sign::Signed as _;
use std::marker::PhantomData;
use std::rc::Rc;
pub fn formatted_payload(arg: List<u8>) -> List<Lexeme> {
    identity::<List<Lexeme>>(List::cons(
        ty_sym(identity::<List<u8>>(List::literal(b"::"))),
        identity::<List<Lexeme>>(List::cons(
            token_name(identity::<List<u8>>(List::literal(b"std"))),
            identity::<List<Lexeme>>(List::cons(
                ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                identity::<List<Lexeme>>(List::cons(
                    token_name(identity::<List<u8>>(List::literal(b"string"))),
                    identity::<List<Lexeme>>(List::cons(
                        ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                        identity::<List<Lexeme>>(List::cons(
                            token_name(identity::<List<u8>>(List::literal(b"ToString"))),
                            identity::<List<Lexeme>>(List::cons(
                                ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                identity::<List<Lexeme>>(List::cons(
                                    token_name(identity::<List<u8>>(List::literal(b"to_string"))),
                                    identity::<List<Lexeme>>(List::cons(
                                        Lexeme::Group(
                                            Delim::Round,
                                            Box::new(identity::<List<Lexeme>>(List::cons(
                                                ty_sym(identity::<List<u8>>(List::literal(b"&"))),
                                                identity::<List<Lexeme>>(List::cons(
                                                    token_name(arg.clone()),
                                                    identity::<List<Lexeme>>(List::nil()),
                                                )),
                                            ))),
                                        ),
                                        identity::<List<Lexeme>>(List::nil()),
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

pub fn generated_step(ts: List<Lexeme>) -> Option<(List<Lexeme>, List<Lexeme>)> {
    match (crate::Bytes::uncons(ts.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => Option::<(List<Lexeme>, List<Lexeme>)>::None,
        Option::Some((Lexeme::Atom(LexKind::NameTok, n), ys)) => {
            if (crate::Bytes::text_equal(n.clone(), identity::<List<u8>>(List::literal(b"while")))
                && ty_starts(
                    token_name(identity::<List<u8>>(List::literal(b"let"))),
                    ys.clone(),
                ))
            {
                {
                    let (head, xs) = split_plain(
                        ty_sym(identity::<List<u8>>(List::literal(b"="))),
                        tl(ys.clone()),
                    );
                    match (crate::Bytes::uncons(xs.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => {
                            Option::<(List<Lexeme>, List<Lexeme>)>::None
                        }
                        Option::Some((y, ysa)) => match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                Option::<(List<Lexeme>, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Atom(LexKind::NameTok, x), ysb)) => {
                                match (crate::Bytes::uncons(ysb.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        Option::<(List<Lexeme>, List<Lexeme>)>::None
                                    }
                                    Option::Some((Lexeme::Atom(_, _), _)) => {
                                        Option::<(List<Lexeme>, List<Lexeme>)>::None
                                    }
                                    Option::Some((Lexeme::Group(Delim::Round, _), _)) => {
                                        Option::<(List<Lexeme>, List<Lexeme>)>::None
                                    }
                                    Option::Some((Lexeme::Group(Delim::Square, _), _)) => {
                                        Option::<(List<Lexeme>, List<Lexeme>)>::None
                                    }
                                    Option::Some((Lexeme::Group(Delim::Curly, p0), ysc)) => {
                                        let body = *p0;
                                        Option::Some((identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(List::literal(
                              b"loop"))), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                              Box::new(append(identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(List::literal(
                                            b"if"))), identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(List::literal(
                                            b"let"))), identity::<List<Lexeme>>(List::nil()))))),
                                  append(head.clone(), identity::<List<Lexeme>>(List::cons(y.clone(),
                                        identity::<List<Lexeme>>(List::cons(token_name(x.clone()),
                                            identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                            Box::new(body.clone())), identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(
                                            List::literal(b"else"))), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                            Box::new(identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(List::literal(
                                            b"break"))), identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(
                                            b";"))), identity::<List<Lexeme>>(List::nil()))))))),
                                            identity::<List<Lexeme>>(List::nil()))))))))))))))),
                            identity::<List<Lexeme>>(List::nil()))))), ysc.clone()))
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
                                Option::<(List<Lexeme>, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => {
                                Option::<(List<Lexeme>, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                                Option::<(List<Lexeme>, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Group(_, _), _)) => {
                                Option::<(List<Lexeme>, List<Lexeme>)>::None
                            }
                            _ => panic!("non-exhaustive match"),
                        },
                        _ => panic!("non-exhaustive match"),
                    }
                }
            } else {
                if (crate::Bytes::text_equal(
                    n.clone(),
                    identity::<List<u8>>(List::literal(b"panic")),
                )) {
                    match (crate::Bytes::uncons(ys.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => {
                            Option::<(List<Lexeme>, List<Lexeme>)>::None
                        }
                        Option::Some((y, ysa)) => match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                Option::<(List<Lexeme>, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Atom(_, _), _)) => {
                                Option::<(List<Lexeme>, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Group(Delim::Round, p0), ysb)) => {
                                let listb = *p0;
                                match (crate::Bytes::uncons(listb.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        Option::<(List<Lexeme>, List<Lexeme>)>::None
                                    }
                                    Option::Some((Lexeme::Atom(LexKind::NameTok, _), _)) => {
                                        Option::<(List<Lexeme>, List<Lexeme>)>::None
                                    }
                                    Option::Some((
                                        Lexeme::Atom(LexKind::LiteralTok, fmt),
                                        ysaa,
                                    )) => match (crate::Bytes::uncons(ysaa.clone())) {
                                        Option::<(Lexeme, List<Lexeme>)>::None => {
                                            Option::<(List<Lexeme>, List<Lexeme>)>::None
                                        }
                                        Option::Some((ya, ysab)) => {
                                            match (crate::Bytes::uncons(ysab.clone())) {
                                                Option::<(Lexeme, List<Lexeme>)>::None => {
                                                    Option::<(List<Lexeme>, List<Lexeme>)>::None
                                                }
                                                Option::Some((
                                                    Lexeme::Atom(LexKind::NameTok, arg),
                                                    ysac,
                                                )) => match (crate::Bytes::uncons(ysac.clone())) {
                                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                                        if (<Lexeme as Equal>::equal(
                                                            y.clone(),
                                                            ty_sym(identity::<List<u8>>(
                                                                List::literal(b"!"),
                                                            )),
                                                        ) && (<Lexeme as Equal>::equal(
                                                            ya.clone(),
                                                            ty_sym(identity::<List<u8>>(
                                                                List::literal(b","),
                                                            )),
                                                        ) && (crate::Bytes::text_equal(
                                                            fmt.clone(),
                                                            identity::<List<u8>>(List::literal(
                                                                b"\"{}\"",
                                                            )),
                                                        ) && decl_name(
                                                            arg.clone(),
                                                        )))) {
                                                            Option::Some((identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(
                                      b"::"))), identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(List::literal(
                                          b"std"))), identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(List::literal(b"panic"))),
                                            identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(List::literal(b"panic_any"))),
                                            identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                            Box::new(formatted_payload(arg.clone()))), identity::<List<Lexeme>>(List::nil()))))))))))))))),
                            ysb.clone()))
                                                        } else {
                                                            Option::<(List<Lexeme>, List<Lexeme>)>::None
                                                        }
                                                    }
                                                    Option::Some((_, _)) => {
                                                        Option::<(List<Lexeme>, List<Lexeme>)>::None
                                                    }
                                                    _ => panic!("non-exhaustive match"),
                                                },
                                                Option::Some((
                                                    Lexeme::Atom(LexKind::LiteralTok, _),
                                                    _,
                                                )) => Option::<(List<Lexeme>, List<Lexeme>)>::None,
                                                Option::Some((
                                                    Lexeme::Atom(LexKind::PunctTok, _),
                                                    _,
                                                )) => Option::<(List<Lexeme>, List<Lexeme>)>::None,
                                                Option::Some((
                                                    Lexeme::Atom(LexKind::CommentTok, _),
                                                    _,
                                                )) => Option::<(List<Lexeme>, List<Lexeme>)>::None,
                                                Option::Some((Lexeme::Group(_, _), _)) => {
                                                    Option::<(List<Lexeme>, List<Lexeme>)>::None
                                                }
                                                _ => panic!("non-exhaustive match"),
                                            }
                                        }
                                        _ => panic!("non-exhaustive match"),
                                    },
                                    Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => {
                                        Option::<(List<Lexeme>, List<Lexeme>)>::None
                                    }
                                    Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                                        Option::<(List<Lexeme>, List<Lexeme>)>::None
                                    }
                                    Option::Some((Lexeme::Group(_, _), _)) => {
                                        Option::<(List<Lexeme>, List<Lexeme>)>::None
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((Lexeme::Group(Delim::Square, _), _)) => {
                                Option::<(List<Lexeme>, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Group(Delim::Curly, _), _)) => {
                                Option::<(List<Lexeme>, List<Lexeme>)>::None
                            }
                            _ => panic!("non-exhaustive match"),
                        },
                        _ => panic!("non-exhaustive match"),
                    }
                } else {
                    Option::<(List<Lexeme>, List<Lexeme>)>::None
                }
            }
        }
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
            Option::<(List<Lexeme>, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => {
            Option::<(List<Lexeme>, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
            Option::<(List<Lexeme>, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Group(_, _), _)) => Option::<(List<Lexeme>, List<Lexeme>)>::None,
        _ => panic!("non-exhaustive match"),
    }
}

pub fn abort_tail(ts: List<Lexeme>) -> Option<List<Lexeme>> {
    let arg = token_name(identity::<List<u8>>(List::literal(b"abort_message")));
    let init = identity::<List<Lexeme>>(List::cons(
        token_name(identity::<List<u8>>(List::literal(b"let"))),
        identity::<List<Lexeme>>(List::cons(
            token_name(identity::<List<u8>>(List::literal(b"mut"))),
            identity::<List<Lexeme>>(List::cons(
                arg.clone(),
                identity::<List<Lexeme>>(List::cons(
                    ty_sym(identity::<List<u8>>(List::literal(b"="))),
                    identity::<List<Lexeme>>(List::cons(
                        token_name(identity::<List<u8>>(List::literal(b"std"))),
                        identity::<List<Lexeme>>(List::cons(
                            ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                            identity::<List<Lexeme>>(List::cons(
                                token_name(identity::<List<u8>>(List::literal(b"string"))),
                                identity::<List<Lexeme>>(List::cons(
                                    ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                    identity::<List<Lexeme>>(List::cons(
                                        token_name(identity::<List<u8>>(List::literal(b"String"))),
                                        identity::<List<Lexeme>>(List::cons(
                                            ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            identity::<List<Lexeme>>(List::cons(
                                                token_name(identity::<List<u8>>(List::literal(
                                                    b"new",
                                                ))),
                                                identity::<List<Lexeme>>(List::cons(
                                                    Lexeme::Group(
                                                        Delim::Round,
                                                        Box::new(identity::<List<Lexeme>>(
                                                            List::nil(),
                                                        )),
                                                    ),
                                                    identity::<List<Lexeme>>(List::cons(
                                                        ty_sym(identity::<List<u8>>(
                                                            List::literal(b";"),
                                                        )),
                                                        identity::<List<Lexeme>>(List::nil()),
                                                    )),
                                                )),
                                            )),
                                        )),
                                    )),
                                )),
                            )),
                        )),
                    )),
                )),
            )),
        )),
    ));
    let tail = drop(size_list(init.clone()), ts.clone());
    let fmt = Lexeme::Atom(
        LexKind::LiteralTok,
        identity::<List<u8>>(List::literal(b"\"{}\"")),
    );
    if (<List<Lexeme> as Equal>::equal(take(size_list(init.clone()), ts.clone()), init.clone())
        && ty_starts(
            token_name(identity::<List<u8>>(List::literal(b"while"))),
            tail.clone(),
        ))
    {
        crate::runtime::Option::bind_borrowed(
            &generated_step(tail.clone()),
            ({
                let init_cap = init.clone();
                let arg_cap = arg.clone();
                let fmt_cap = fmt.clone();
                Rc::new(
                    move |a: (List<Lexeme>, List<Lexeme>)| -> Option<List<Lexeme>> {
                        {
                            let (body, rest) = a.clone();
                            if (<List<Lexeme> as Equal>::equal(
                                rest.clone(),
                                identity::<List<Lexeme>>(List::cons(
                                    token_name(identity::<List<u8>>(List::literal(b"panic"))),
                                    identity::<List<Lexeme>>(List::cons(
                                        ty_sym(identity::<List<u8>>(List::literal(b"!"))),
                                        identity::<List<Lexeme>>(List::cons(
                                            Lexeme::Group(
                                                Delim::Round,
                                                Box::new(identity::<List<Lexeme>>(List::cons(
                                                    fmt_cap.clone(),
                                                    identity::<List<Lexeme>>(List::cons(
                                                        ty_sym(identity::<List<u8>>(
                                                            List::literal(b","),
                                                        )),
                                                        identity::<List<Lexeme>>(List::cons(
                                                            arg_cap.clone(),
                                                            identity::<List<Lexeme>>(List::nil()),
                                                        )),
                                                    )),
                                                ))),
                                            ),
                                            identity::<List<Lexeme>>(List::nil()),
                                        )),
                                    )),
                                )),
                            )) {
                                Option::Some(append(
                                    init_cap.clone(),
                                    append(
                                        body.clone(),
                                        identity::<List<Lexeme>>(List::cons(
                                            ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            identity::<List<Lexeme>>(List::cons(
                                                token_name(identity::<List<u8>>(List::literal(
                                                    b"std",
                                                ))),
                                                identity::<List<Lexeme>>(List::cons(
                                                    ty_sym(identity::<List<u8>>(List::literal(
                                                        b"::",
                                                    ))),
                                                    identity::<List<Lexeme>>(List::cons(
                                                        token_name(identity::<List<u8>>(
                                                            List::literal(b"panic"),
                                                        )),
                                                        identity::<List<Lexeme>>(List::cons(
                                                            ty_sym(identity::<List<u8>>(
                                                                List::literal(b"::"),
                                                            )),
                                                            identity::<List<Lexeme>>(List::cons(
                                                                token_name(identity::<List<u8>>(
                                                                    List::literal(b"panic_any"),
                                                                )),
                                                                identity::<List<Lexeme>>(
                                                                    List::cons(
                                                                        Lexeme::Group(
                                                                            Delim::Round,
                                                                            Box::new(identity::<
                                                                                List<Lexeme>,
                                                                            >(
                                                                                List::cons(
                                                                                    arg_cap.clone(),
                                                                                    identity::<
                                                                                        List<
                                                                                            Lexeme,
                                                                                        >,
                                                                                    >(
                                                                                        List::nil()
                                                                                    ),
                                                                                ),
                                                                            )),
                                                                        ),
                                                                        identity::<List<Lexeme>>(
                                                                            List::nil(),
                                                                        ),
                                                                    ),
                                                                ),
                                                            )),
                                                        )),
                                                    )),
                                                )),
                                            )),
                                        )),
                                    ),
                                ))
                            } else {
                                Option::<List<Lexeme>>::None
                            }
                        }
                    },
                )
            }) as Rc<dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<List<Lexeme>>>,
        )
    } else {
        Option::<List<Lexeme>>::None
    }
}

pub fn pattern_witness(tab: Symtab, name: List<u8>, ts: List<Lexeme>) -> Option<List<Lexeme>> {
    crate::runtime::Option::bind_borrowed(
        &generic_args(ty_fuel(ts.clone()), tab.clone(), ts.clone()),
        ({
            let name_cap = name.clone();
            Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<List<Lexeme>> {
                {
                    let (us, tail) = a.clone();
                    if (null(us.clone())) {
                        Option::<List<Lexeme>>::None
                    } else {
                        match (crate::Bytes::uncons(tail.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                if (crate::Bytes::text_equal(
                                    name_cap.clone(),
                                    identity::<List<u8>>(List::literal(b"PhantomData")),
                                ) && (size_list(us.clone()) == <BigInt as One>::one()
                                    && (null(tail.clone())
                                        || ty_starts(
                                            ty_sym(identity::<List<u8>>(List::literal(b","))),
                                            tail.clone(),
                                        ))))
                                {
                                    Option::Some(tail.clone())
                                } else {
                                    Option::<List<Lexeme>>::None
                                }
                            }
                            Option::Some((Lexeme::Atom(LexKind::NameTok, _), _)) => {
                                if (crate::Bytes::text_equal(
                                    name_cap.clone(),
                                    identity::<List<u8>>(List::literal(b"PhantomData")),
                                ) && (size_list(us.clone()) == <BigInt as One>::one()
                                    && (null(tail.clone())
                                        || ty_starts(
                                            ty_sym(identity::<List<u8>>(List::literal(b","))),
                                            tail.clone(),
                                        ))))
                                {
                                    Option::Some(tail.clone())
                                } else {
                                    Option::<List<Lexeme>>::None
                                }
                            }
                            Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
                                if (crate::Bytes::text_equal(
                                    name_cap.clone(),
                                    identity::<List<u8>>(List::literal(b"PhantomData")),
                                ) && (size_list(us.clone()) == <BigInt as One>::one()
                                    && (null(tail.clone())
                                        || ty_starts(
                                            ty_sym(identity::<List<u8>>(List::literal(b","))),
                                            tail.clone(),
                                        ))))
                                {
                                    Option::Some(tail.clone())
                                } else {
                                    Option::<List<Lexeme>>::None
                                }
                            }
                            Option::Some((Lexeme::Atom(LexKind::PunctTok, sep), ys)) => {
                                match (crate::Bytes::uncons(ys.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        if (crate::Bytes::text_equal(
                                            name_cap.clone(),
                                            identity::<List<u8>>(List::literal(b"PhantomData")),
                                        ) && (size_list(us.clone()) == <BigInt as One>::one()
                                            && (null(tail.clone())
                                                || ty_starts(
                                                    ty_sym(identity::<List<u8>>(List::literal(
                                                        b",",
                                                    ))),
                                                    tail.clone(),
                                                ))))
                                        {
                                            Option::Some(tail.clone())
                                        } else {
                                            Option::<List<Lexeme>>::None
                                        }
                                    }
                                    Option::Some((Lexeme::Atom(LexKind::NameTok, n), ysa)) => {
                                        match (crate::Bytes::uncons(ysa.clone())) {
                                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                                if (crate::Bytes::text_equal(
                                                    name_cap.clone(),
                                                    identity::<List<u8>>(List::literal(
                                                        b"PhantomData",
                                                    )),
                                                ) && (size_list(us.clone())
                                                    == <BigInt as One>::one()
                                                    && (null(tail.clone())
                                                        || ty_starts(
                                                            ty_sym(identity::<List<u8>>(
                                                                List::literal(b","),
                                                            )),
                                                            tail.clone(),
                                                        ))))
                                                {
                                                    Option::Some(tail.clone())
                                                } else {
                                                    Option::<List<Lexeme>>::None
                                                }
                                            }
                                            Option::Some((Lexeme::Atom(_, _), _)) => {
                                                if (crate::Bytes::text_equal(
                                                    name_cap.clone(),
                                                    identity::<List<u8>>(List::literal(
                                                        b"PhantomData",
                                                    )),
                                                ) && (size_list(us.clone())
                                                    == <BigInt as One>::one()
                                                    && (null(tail.clone())
                                                        || ty_starts(
                                                            ty_sym(identity::<List<u8>>(
                                                                List::literal(b","),
                                                            )),
                                                            tail.clone(),
                                                        ))))
                                                {
                                                    Option::Some(tail.clone())
                                                } else {
                                                    Option::<List<Lexeme>>::None
                                                }
                                            }
                                            Option::Some((Lexeme::Group(Delim::Round, _), _)) => {
                                                if (crate::Bytes::text_equal(
                                                    sep.clone(),
                                                    identity::<List<u8>>(List::literal(b"::")),
                                                ) && decl_name(n.clone()))
                                                {
                                                    Option::Some(tail.clone())
                                                } else {
                                                    Option::<List<Lexeme>>::None
                                                }
                                            }
                                            Option::Some((Lexeme::Group(Delim::Square, _), _)) => {
                                                if (crate::Bytes::text_equal(
                                                    name_cap.clone(),
                                                    identity::<List<u8>>(List::literal(
                                                        b"PhantomData",
                                                    )),
                                                ) && (size_list(us.clone())
                                                    == <BigInt as One>::one()
                                                    && (null(tail.clone())
                                                        || ty_starts(
                                                            ty_sym(identity::<List<u8>>(
                                                                List::literal(b","),
                                                            )),
                                                            tail.clone(),
                                                        ))))
                                                {
                                                    Option::Some(tail.clone())
                                                } else {
                                                    Option::<List<Lexeme>>::None
                                                }
                                            }
                                            Option::Some((Lexeme::Group(Delim::Curly, _), _)) => {
                                                if (crate::Bytes::text_equal(
                                                    name_cap.clone(),
                                                    identity::<List<u8>>(List::literal(
                                                        b"PhantomData",
                                                    )),
                                                ) && (size_list(us.clone())
                                                    == <BigInt as One>::one()
                                                    && (null(tail.clone())
                                                        || ty_starts(
                                                            ty_sym(identity::<List<u8>>(
                                                                List::literal(b","),
                                                            )),
                                                            tail.clone(),
                                                        ))))
                                                {
                                                    Option::Some(tail.clone())
                                                } else {
                                                    Option::<List<Lexeme>>::None
                                                }
                                            }
                                            _ => panic!("non-exhaustive match"),
                                        }
                                    }
                                    Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
                                        if (crate::Bytes::text_equal(
                                            name_cap.clone(),
                                            identity::<List<u8>>(List::literal(b"PhantomData")),
                                        ) && (size_list(us.clone()) == <BigInt as One>::one()
                                            && (null(tail.clone())
                                                || ty_starts(
                                                    ty_sym(identity::<List<u8>>(List::literal(
                                                        b",",
                                                    ))),
                                                    tail.clone(),
                                                ))))
                                        {
                                            Option::Some(tail.clone())
                                        } else {
                                            Option::<List<Lexeme>>::None
                                        }
                                    }
                                    Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => {
                                        if (crate::Bytes::text_equal(
                                            name_cap.clone(),
                                            identity::<List<u8>>(List::literal(b"PhantomData")),
                                        ) && (size_list(us.clone()) == <BigInt as One>::one()
                                            && (null(tail.clone())
                                                || ty_starts(
                                                    ty_sym(identity::<List<u8>>(List::literal(
                                                        b",",
                                                    ))),
                                                    tail.clone(),
                                                ))))
                                        {
                                            Option::Some(tail.clone())
                                        } else {
                                            Option::<List<Lexeme>>::None
                                        }
                                    }
                                    Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                                        if (crate::Bytes::text_equal(
                                            name_cap.clone(),
                                            identity::<List<u8>>(List::literal(b"PhantomData")),
                                        ) && (size_list(us.clone()) == <BigInt as One>::one()
                                            && (null(tail.clone())
                                                || ty_starts(
                                                    ty_sym(identity::<List<u8>>(List::literal(
                                                        b",",
                                                    ))),
                                                    tail.clone(),
                                                ))))
                                        {
                                            Option::Some(tail.clone())
                                        } else {
                                            Option::<List<Lexeme>>::None
                                        }
                                    }
                                    Option::Some((Lexeme::Group(_, _), _)) => {
                                        if (crate::Bytes::text_equal(
                                            name_cap.clone(),
                                            identity::<List<u8>>(List::literal(b"PhantomData")),
                                        ) && (size_list(us.clone()) == <BigInt as One>::one()
                                            && (null(tail.clone())
                                                || ty_starts(
                                                    ty_sym(identity::<List<u8>>(List::literal(
                                                        b",",
                                                    ))),
                                                    tail.clone(),
                                                ))))
                                        {
                                            Option::Some(tail.clone())
                                        } else {
                                            Option::<List<Lexeme>>::None
                                        }
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                                if (crate::Bytes::text_equal(
                                    name_cap.clone(),
                                    identity::<List<u8>>(List::literal(b"PhantomData")),
                                ) && (size_list(us.clone()) == <BigInt as One>::one()
                                    && (null(tail.clone())
                                        || ty_starts(
                                            ty_sym(identity::<List<u8>>(List::literal(b","))),
                                            tail.clone(),
                                        ))))
                                {
                                    Option::Some(tail.clone())
                                } else {
                                    Option::<List<Lexeme>>::None
                                }
                            }
                            Option::Some((Lexeme::Group(_, _), _)) => {
                                if (crate::Bytes::text_equal(
                                    name_cap.clone(),
                                    identity::<List<u8>>(List::literal(b"PhantomData")),
                                ) && (size_list(us.clone()) == <BigInt as One>::one()
                                    && (null(tail.clone())
                                        || ty_starts(
                                            ty_sym(identity::<List<u8>>(List::literal(b","))),
                                            tail.clone(),
                                        ))))
                                {
                                    Option::Some(tail.clone())
                                } else {
                                    Option::<List<Lexeme>>::None
                                }
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                }
            })
        }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<List<Lexeme>>>,
    )
}

pub fn generated_pattern_tokens(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> List<Lexeme> {
    if (fuel.clone() == BigInt::ZERO) {
        ts.clone()
    } else {
        {
            let sub = ({
                let tab_cap = tab.clone();
                Rc::new(move |a: List<Lexeme>| -> List<Lexeme> {
                    generated_pattern_tokens(
                        match ((fuel.clone(), <BigInt as One>::one().clone())) {
                            (m, n) => {
                                if (m <= n) {
                                    BigInt::ZERO
                                } else {
                                    m - n
                                }
                            }
                        },
                        tab_cap.clone(),
                        a.clone(),
                    )
                })
            }) as Rc<dyn Fn(List<Lexeme>) -> List<Lexeme>>;
            match (crate::Bytes::uncons(ts.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => identity::<List<Lexeme>>(List::nil()),
                Option::Some((Lexeme::Atom(LexKind::NameTok, n), ys)) => {
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Atom(LexKind::NameTok, n.clone()),
                        (*sub)(
                            match (pattern_witness(tab.clone(), n.clone(), ys.clone())) {
                                Option::<List<Lexeme>>::None => ys.clone(),
                                Option::Some(a) => id(a.clone()),
                                _ => panic!("non-exhaustive match"),
                            },
                        ),
                    ))
                }
                Option::Some((Lexeme::Atom(LexKind::LiteralTok, n), ys)) => {
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Atom(LexKind::LiteralTok, n.clone()),
                        (*sub)(ys.clone()),
                    ))
                }
                Option::Some((Lexeme::Atom(LexKind::PunctTok, n), ys)) => {
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Atom(LexKind::PunctTok, n.clone()),
                        (*sub)(ys.clone()),
                    ))
                }
                Option::Some((Lexeme::Atom(LexKind::CommentTok, n), ys)) => {
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Atom(LexKind::CommentTok, n.clone()),
                        (*sub)(ys.clone()),
                    ))
                }
                Option::Some((Lexeme::Group(Delim::Round, p0), ys)) => {
                    let xs = *p0;
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Group(Delim::Round, Box::new((*sub)(xs.clone()))),
                        (*sub)(ys.clone()),
                    ))
                }
                Option::Some((Lexeme::Group(Delim::Square, p0), ys)) => {
                    let xs = *p0;
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Group(Delim::Square, Box::new(xs.clone())),
                        (*sub)(ys.clone()),
                    ))
                }
                Option::Some((Lexeme::Group(Delim::Curly, p0), ys)) => {
                    let xs = *p0;
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Group(Delim::Curly, Box::new(xs.clone())),
                        (*sub)(ys.clone()),
                    ))
                }
                _ => panic!("non-exhaustive match"),
            }
        }
    }
}

pub fn generated_arms(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> List<Lexeme> {
    if (fuel.clone() == BigInt::ZERO) {
        ts.clone()
    } else {
        {
            let (lhs, xs) = split_plain(
                ty_sym(identity::<List<u8>>(List::literal(b"=>"))),
                ts.clone(),
            );
            match (crate::Bytes::uncons(xs.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => ts.clone(),
                Option::Some((y, ys)) => {
                    let (p, guard) = split_plain(
                        token_name(identity::<List<u8>>(List::literal(b"if"))),
                        lhs.clone(),
                    );
                    {
                        let head = append(
                            generated_pattern_tokens(ty_fuel(p.clone()), tab.clone(), p.clone()),
                            append(
                                guard.clone(),
                                identity::<List<Lexeme>>(List::cons(
                                    y.clone(),
                                    identity::<List<Lexeme>>(List::nil()),
                                )),
                            ),
                        );
                        let n = expression_fuel(ys.clone());
                        match (read_statement_expr(
                            ({
                                let tab_cap = tab.clone();
                                let n_cap = n.clone();
                                Rc::new(move |a: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                                    read_prefix(n_cap.clone(), tab_cap.clone(), true, a.clone())
                                })
                            })
                                as Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
                            ({
                                let tab_cap = tab.clone();
                                Rc::new(move |a: Expr, b: List<Lexeme>| -> Option<(Expr,
                        List<Lexeme>)> {
                        crate::parser::read_suffix_borrowed(n.clone(), tab_cap.clone(),
                          true, &BigInt::ZERO, a.clone(), b.clone())
                      })
                            })
                                as Rc<dyn Fn(Expr, List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
                            ys.clone(),
                        )) {
                            Option::<(Expr, List<Lexeme>)>::None => ts.clone(),
                            Option::Some((_, tail)) => {
                                let more = if (ty_starts(
                                    ty_sym(identity::<List<u8>>(List::literal(b","))),
                                    tail.clone(),
                                )) {
                                    tl(tail.clone())
                                } else {
                                    tail.clone()
                                };
                                append(
                                    head.clone(),
                                    append(
                                        take(
                                            match ((
                                                size_list(ys.clone()).clone(),
                                                size_list(more.clone()).clone(),
                                            )) {
                                                (m, n) => {
                                                    if (m <= n) {
                                                        BigInt::ZERO
                                                    } else {
                                                        m - n
                                                    }
                                                }
                                            },
                                            ys.clone(),
                                        ),
                                        generated_arms(
                                            match ((fuel, <BigInt as One>::one().clone())) {
                                                (m, n) => {
                                                    if (m <= n) {
                                                        BigInt::ZERO
                                                    } else {
                                                        m - n
                                                    }
                                                }
                                            },
                                            tab.clone(),
                                            more.clone(),
                                        ),
                                    ),
                                )
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                }
                _ => panic!("non-exhaustive match"),
            }
        }
    }
}

pub fn witnessed_call(
    tab: Symtab,
    heads: List<(u64, (u64, bool))>,
    f: List<u8>,
    call: List<Lexeme>,
    arms: List<Lexeme>,
) -> Option<List<Lexeme>> {
    match (crate::Bytes::uncons(arms.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => Option::<List<Lexeme>>::None,
        Option::Some((Lexeme::Atom(LexKind::NameTok, owner), ys)) => {
            bind(
                symbol(tab.clone(), f.clone()),
                ({
                    let arms_cap = arms.clone();
                    let call_cap = call.clone();
                    let ys_cap = ys.clone();
                    let heads_cap = heads.clone();
                    let owner_cap = owner.clone();
                    let tab_cap = tab.clone();
                    Rc::new(move |callee: u64| -> Option<List<Lexeme>> {
                        bind(
                            symbol(tab_cap.clone(), owner_cap.clone()),
                            ({
                                let arms_capa = arms_cap.clone();
                                let call_capa = call_cap.clone();
                                let ys_capa = ys_cap.clone();
                                let owner_capa = owner_cap.clone();
                                let tab_capa = tab_cap.clone();
                                let callee_cap = callee;
                                let heads_capa = heads_cap.clone();
                                Rc::new(move |result: u64| -> Option<List<Lexeme>> {
                                    crate::runtime::Option::bind_borrowed(
                                        &map_of(heads_capa.clone(), callee_cap),
                                        ({
                                            let arms_capb = arms_capa.clone();
                                            let call_capb = call_capa.clone();
                                            let ys_capb = ys_capa.clone();
                                            let owner_capb = owner_capa.clone();
                                            let tab_capb = tab_capa.clone();
                                            Rc::new(move |a: (u64, bool)| -> Option<List<Lexeme>> {
                                                {
                                                    let (actual, fixed) = a;
                                                    crate::runtime::Option::bind_borrowed(
                                                        &(if (actual == result) {
                                                            Option::Some(Unit::Unity)
                                                        } else {
                                                            Option::<Unit>::None
                                                        }),
                                                        ({
                                                            let arms_capc = arms_capb.clone();
                                                            let call_capc = call_capb.clone();
                                                            let fixed_cap = fixed;
                                                            let ys_capc = ys_capb.clone();
                                                            let owner_capc = owner_capb.clone();
                                                            let tab_capc = tab_capb.clone();
                                                            Rc::new(move |_: Unit| -> Option<List<Lexeme>> {
                                            bind(pattern_witness(tab_capc.clone(), owner_capc.clone(),
                                            ys_capc.clone()), ({
                                            let owner_capd = owner_capc.clone();
                                            let ys_capd = ys_capc.clone();
                                            let tab_capd = tab_capc.clone();
                                            let arms_capd = arms_capc.clone();
                                            let call_capd = call_capc.clone();
                                            Rc::new(move |suffix: List<Lexeme>| -> Option<List<Lexeme>> {
                                            if (fixed_cap) {
                                            Option::Some(identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(List::literal(
                                            b"match"))), append(call_capd.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                            Box::new(generated_arms(size_list(arms_capd.clone()),
                                            tab_capd.clone(), arms_capd.clone()))), identity::<List<Lexeme>>(List::nil())))))))
                                            } else {
                                            crate::runtime::Option::bind_borrowed(&ty_open_angles(tl(ys_capd.clone())),
                                            ({
                                            let suffix_cap = suffix.clone();
                                            let call_cape = call_capd.clone();
                                            let owner_cape = owner_capd.clone();
                                            Rc::new(move |aa: (List<Lexeme>, List<Lexeme>)| -> Option<List<Lexeme>> {
                                            {
                                            let (args, _) = aa.clone();
                                            {
                                            let ty = append(identity::<List<Lexeme>>(List::cons(token_name(owner_cape.clone()),
                                            identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b"<"))),
                                            identity::<List<Lexeme>>(List::nil()))))), append(args.clone(),
                                            identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b">"))),
                                            identity::<List<Lexeme>>(List::nil())))));
                                            let value = append(identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(
                                            b"::"))), identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(List::literal(
                                            b"std"))), identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(List::literal(b"convert"))),
                                            identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(List::literal(b"identity"))),
                                            identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b"<"))),
                                            identity::<List<Lexeme>>(List::nil()))))))))))))))))),
                                            append(ty.clone(), identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(
                                            b">"))), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                            Box::new(call_cape.clone())), identity::<List<Lexeme>>(List::nil())))))));
                                            Option::Some(identity::<List<Lexeme>>(List::cons(token_name(identity::<List<u8>>(List::literal(
                                            b"match"))), append(value.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                            Box::new(identity::<List<Lexeme>>(List::cons(token_name(owner_cape.clone()),
                                            suffix_cap.clone())))), identity::<List<Lexeme>>(List::nil())))))))
                                            }
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<List<Lexeme>>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<List<Lexeme>>>)
                                            })
                                                        })
                                                            as Rc<
                                                                dyn Fn(
                                                                    Unit,
                                                                )
                                                                    -> Option<List<Lexeme>>,
                                                            >,
                                                    )
                                                }
                                            })
                                        })
                                            as Rc<dyn Fn((u64, bool)) -> Option<List<Lexeme>>>,
                                    )
                                })
                            })
                                as Rc<dyn Fn(u64) -> Option<List<Lexeme>>>,
                        )
                    })
                }) as Rc<dyn Fn(u64) -> Option<List<Lexeme>>>,
            )
        }
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => Option::<List<Lexeme>>::None,
        Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => Option::<List<Lexeme>>::None,
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => Option::<List<Lexeme>>::None,
        Option::Some((Lexeme::Group(_, _), _)) => Option::<List<Lexeme>>::None,
        _ => panic!("non-exhaustive match"),
    }
}

pub fn typed_name(tab: Symtab, ps: List<Pat>, ts: List<Lexeme>) -> bool {
    match (crate::Bytes::uncons(ts.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => false,
        Option::Some((Lexeme::Atom(LexKind::NameTok, x), ys)) => {
            match (crate::Bytes::uncons(ys.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => match (symbol(tab.clone(), x.clone())) {
                    Option::<u64>::None => false,
                    Option::Some(i) => list_ex(
                        ({
                            Rc::new(move |a: Pat| -> bool {
                                match (a.clone()) {
                                    Pat::PWild => false,
                                    Pat::PRawIdent(aa) => i == aa,
                                    Pat::PVar(Mut::Shared, _) => false,
                                    Pat::PVar(Mut::Mut, Ident::Raw(aa)) => i == aa,
                                    Pat::PVar(Mut::Mut, Ident::Local(_, _)) => false,
                                    Pat::PVar(Mut::Mut, Ident::Global(_, _)) => false,
                                    Pat::PVar(Mut::Mut, Ident::Gen(_)) => false,
                                    Pat::PAt(_, _, _) => false,
                                    Pat::PLit(_) => false,
                                    Pat::PRef(_, _) => false,
                                    Pat::PTuple(_) => false,
                                    Pat::PCtor(_, _) => false,
                                    Pat::PAssocUnit(_, _, _) => false,
                                    Pat::PStruct(_, _, _) => false,
                                    Pat::POr(_) => false,
                                    Pat::PRange(_, _, _) => false,
                                }
                            })
                        }) as Rc<dyn Fn(Pat) -> bool>,
                        ps.clone(),
                    ),
                    _ => panic!("non-exhaustive match"),
                },
                Option::Some((_, _)) => false,
                _ => panic!("non-exhaustive match"),
            }
        }
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => false,
        Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => false,
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => false,
        Option::Some((Lexeme::Group(_, _), _)) => false,
        _ => panic!("non-exhaustive match"),
    }
}

pub fn typed_input(tab: Symtab, ps: List<Pat>, ts: List<Lexeme>) -> bool {
    match (crate::Bytes::uncons(ts.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => typed_name(tab.clone(), ps.clone(), ts.clone()),
        Option::Some((Lexeme::Atom(_, _), _)) => typed_name(tab.clone(), ps.clone(), ts.clone()),
        Option::Some((Lexeme::Group(Delim::Round, p0), ys)) => {
            let xs = *p0;
            match (crate::Bytes::uncons(ys.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => list_all(
                    ({
                        let ps_cap = ps.clone();
                        let tab_cap = tab.clone();
                        Rc::new(move |a: List<Lexeme>| -> bool {
                            typed_name(tab_cap.clone(), ps_cap.clone(), a.clone())
                        })
                    }) as Rc<dyn Fn(List<Lexeme>) -> bool>,
                    ty_csv(xs.clone()),
                ),
                Option::Some((_, _)) => typed_name(tab.clone(), ps.clone(), ts.clone()),
                _ => panic!("non-exhaustive match"),
            }
        }
        Option::Some((Lexeme::Group(Delim::Square, _), _)) => {
            typed_name(tab.clone(), ps.clone(), ts.clone())
        }
        Option::Some((Lexeme::Group(Delim::Curly, _), _)) => {
            typed_name(tab.clone(), ps.clone(), ts.clone())
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn generated_body(
    tab: Symtab,
    heads: List<(u64, (u64, bool))>,
    ps: List<Pat>,
    ts: List<Lexeme>,
) -> List<Lexeme> {
    match (crate::Bytes::uncons(ts.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => ts.clone(),
        Option::Some((Lexeme::Atom(LexKind::NameTok, n), ys)) => {
            if (crate::Bytes::text_equal(n.clone(), identity::<List<u8>>(List::literal(b"match"))))
            {
                match (crate::Bytes::uncons(ys.clone())) {
                    Option::<(Lexeme, List<Lexeme>)>::None => ts.clone(),
                    Option::Some((Lexeme::Atom(LexKind::NameTok, lista), ysa)) => {
                        match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => ts.clone(),
                            Option::Some((Lexeme::Atom(_, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Round, p0), ysb)) => {
                                let arms = *p0;
                                match (crate::Bytes::uncons(ysb.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => ts.clone(),
                                    Option::Some((Lexeme::Atom(_, _), _)) => ts.clone(),
                                    Option::Some((Lexeme::Group(Delim::Round, _), _)) => ts.clone(),
                                    Option::Some((Lexeme::Group(Delim::Square, _), _)) => {
                                        ts.clone()
                                    }
                                    Option::Some((Lexeme::Group(Delim::Curly, p0), ysc)) => {
                                        let armsa = *p0;
                                        match (crate::Bytes::uncons(ysc.clone())) {
                                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                                if (typed_name(
                                                    tab.clone(),
                                                    ps.clone(),
                                                    identity::<List<Lexeme>>(List::cons(
                                                        token_name(lista.clone()),
                                                        identity::<List<Lexeme>>(List::nil()),
                                                    )),
                                                ) || list_ex(
                                                    Rc::new(move |a: Pat| -> bool {
                                                        match (a.clone()) {
                                                            Pat::PWild => true,
                                                            Pat::PRawIdent(_) => false,
                                                            Pat::PVar(Mut::Shared, _) => true,
                                                            Pat::PVar(Mut::Mut, Ident::Raw(_)) => {
                                                                false
                                                            }
                                                            Pat::PVar(
                                                                Mut::Mut,
                                                                Ident::Local(_, _),
                                                            ) => true,
                                                            Pat::PVar(
                                                                Mut::Mut,
                                                                Ident::Global(_, _),
                                                            ) => true,
                                                            Pat::PVar(Mut::Mut, Ident::Gen(_)) => {
                                                                true
                                                            }
                                                            Pat::PAt(_, _, _) => true,
                                                            Pat::PLit(_) => true,
                                                            Pat::PRef(_, _) => true,
                                                            Pat::PTuple(_) => true,
                                                            Pat::PCtor(_, _) => true,
                                                            Pat::PAssocUnit(_, _, _) => true,
                                                            Pat::PStruct(_, _, _) => true,
                                                            Pat::POr(_) => true,
                                                            Pat::PRange(_, _, _) => true,
                                                        }
                                                    })
                                                        as Rc<dyn Fn(Pat) -> bool>,
                                                    ps.clone(),
                                                )) {
                                                    ts.clone()
                                                } else {
                                                    match (witnessed_call(
                                                        tab.clone(),
                                                        heads.clone(),
                                                        lista.clone(),
                                                        identity::<List<Lexeme>>(List::cons(
                                                            token_name(lista.clone()),
                                                            identity::<List<Lexeme>>(List::cons(
                                                                Lexeme::Group(
                                                                    Delim::Round,
                                                                    Box::new(arms.clone()),
                                                                ),
                                                                identity::<List<Lexeme>>(
                                                                    List::nil(),
                                                                ),
                                                            )),
                                                        )),
                                                        armsa.clone(),
                                                    )) {
                                                        Option::<List<Lexeme>>::None => ts.clone(),
                                                        Option::Some(a) => id(a.clone()),
                                                        _ => panic!("non-exhaustive match"),
                                                    }
                                                }
                                            }
                                            Option::Some((_, _)) => ts.clone(),
                                            _ => panic!("non-exhaustive match"),
                                        }
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((Lexeme::Group(Delim::Square, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Curly, p0), ysb)) => {
                                let arms = *p0;
                                match (crate::Bytes::uncons(ysb.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        if (typed_input(
                                            tab.clone(),
                                            ps.clone(),
                                            identity::<List<Lexeme>>(List::cons(
                                                Lexeme::Atom(LexKind::NameTok, lista.clone()),
                                                identity::<List<Lexeme>>(List::nil()),
                                            )),
                                        )) {
                                            identity::<List<Lexeme>>(List::cons(
                                                token_name(n.clone()),
                                                identity::<List<Lexeme>>(List::cons(
                                                    Lexeme::Atom(LexKind::NameTok, lista.clone()),
                                                    identity::<List<Lexeme>>(List::cons(
                                                        Lexeme::Group(
                                                            Delim::Curly,
                                                            Box::new(generated_arms(
                                                                size_list(arms.clone()),
                                                                tab.clone(),
                                                                arms.clone(),
                                                            )),
                                                        ),
                                                        identity::<List<Lexeme>>(List::nil()),
                                                    )),
                                                )),
                                            ))
                                        } else {
                                            ts.clone()
                                        }
                                    }
                                    Option::Some((_, _)) => ts.clone(),
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                    Option::Some((Lexeme::Atom(LexKind::LiteralTok, lista), ysa)) => {
                        match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => ts.clone(),
                            Option::Some((Lexeme::Atom(_, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Round, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Square, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Curly, p0), ysb)) => {
                                let arms = *p0;
                                match (crate::Bytes::uncons(ysb.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        if (typed_input(
                                            tab.clone(),
                                            ps.clone(),
                                            identity::<List<Lexeme>>(List::cons(
                                                Lexeme::Atom(LexKind::LiteralTok, lista.clone()),
                                                identity::<List<Lexeme>>(List::nil()),
                                            )),
                                        )) {
                                            identity::<List<Lexeme>>(List::cons(
                                                token_name(n.clone()),
                                                identity::<List<Lexeme>>(List::cons(
                                                    Lexeme::Atom(
                                                        LexKind::LiteralTok,
                                                        lista.clone(),
                                                    ),
                                                    identity::<List<Lexeme>>(List::cons(
                                                        Lexeme::Group(
                                                            Delim::Curly,
                                                            Box::new(generated_arms(
                                                                size_list(arms.clone()),
                                                                tab.clone(),
                                                                arms.clone(),
                                                            )),
                                                        ),
                                                        identity::<List<Lexeme>>(List::nil()),
                                                    )),
                                                )),
                                            ))
                                        } else {
                                            ts.clone()
                                        }
                                    }
                                    Option::Some((_, _)) => ts.clone(),
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                    Option::Some((Lexeme::Atom(LexKind::PunctTok, lista), ysa)) => {
                        match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => ts.clone(),
                            Option::Some((Lexeme::Atom(_, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Round, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Square, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Curly, p0), ysb)) => {
                                let arms = *p0;
                                match (crate::Bytes::uncons(ysb.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        if (typed_input(
                                            tab.clone(),
                                            ps.clone(),
                                            identity::<List<Lexeme>>(List::cons(
                                                Lexeme::Atom(LexKind::PunctTok, lista.clone()),
                                                identity::<List<Lexeme>>(List::nil()),
                                            )),
                                        )) {
                                            identity::<List<Lexeme>>(List::cons(
                                                token_name(n.clone()),
                                                identity::<List<Lexeme>>(List::cons(
                                                    Lexeme::Atom(LexKind::PunctTok, lista.clone()),
                                                    identity::<List<Lexeme>>(List::cons(
                                                        Lexeme::Group(
                                                            Delim::Curly,
                                                            Box::new(generated_arms(
                                                                size_list(arms.clone()),
                                                                tab.clone(),
                                                                arms.clone(),
                                                            )),
                                                        ),
                                                        identity::<List<Lexeme>>(List::nil()),
                                                    )),
                                                )),
                                            ))
                                        } else {
                                            ts.clone()
                                        }
                                    }
                                    Option::Some((_, _)) => ts.clone(),
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                    Option::Some((Lexeme::Atom(LexKind::CommentTok, lista), ysa)) => {
                        match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => ts.clone(),
                            Option::Some((Lexeme::Atom(_, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Round, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Square, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Curly, p0), ysb)) => {
                                let arms = *p0;
                                match (crate::Bytes::uncons(ysb.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        if (typed_input(
                                            tab.clone(),
                                            ps.clone(),
                                            identity::<List<Lexeme>>(List::cons(
                                                Lexeme::Atom(LexKind::CommentTok, lista.clone()),
                                                identity::<List<Lexeme>>(List::nil()),
                                            )),
                                        )) {
                                            identity::<List<Lexeme>>(List::cons(
                                                token_name(n.clone()),
                                                identity::<List<Lexeme>>(List::cons(
                                                    Lexeme::Atom(
                                                        LexKind::CommentTok,
                                                        lista.clone(),
                                                    ),
                                                    identity::<List<Lexeme>>(List::cons(
                                                        Lexeme::Group(
                                                            Delim::Curly,
                                                            Box::new(generated_arms(
                                                                size_list(arms.clone()),
                                                                tab.clone(),
                                                                arms.clone(),
                                                            )),
                                                        ),
                                                        identity::<List<Lexeme>>(List::nil()),
                                                    )),
                                                )),
                                            ))
                                        } else {
                                            ts.clone()
                                        }
                                    }
                                    Option::Some((_, _)) => ts.clone(),
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                    Option::Some((Lexeme::Group(delim, p0), ysa)) => {
                        let lista = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => ts.clone(),
                            Option::Some((Lexeme::Atom(_, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Round, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Square, _), _)) => ts.clone(),
                            Option::Some((Lexeme::Group(Delim::Curly, p0), ysb)) => {
                                let arms = *p0;
                                match (crate::Bytes::uncons(ysb.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        if (typed_input(
                                            tab.clone(),
                                            ps.clone(),
                                            identity::<List<Lexeme>>(List::cons(
                                                Lexeme::Group(
                                                    delim.clone(),
                                                    Box::new(lista.clone()),
                                                ),
                                                identity::<List<Lexeme>>(List::nil()),
                                            )),
                                        )) {
                                            identity::<List<Lexeme>>(List::cons(
                                                token_name(n.clone()),
                                                identity::<List<Lexeme>>(List::cons(
                                                    Lexeme::Group(delim, Box::new(lista.clone())),
                                                    identity::<List<Lexeme>>(List::cons(
                                                        Lexeme::Group(
                                                            Delim::Curly,
                                                            Box::new(generated_arms(
                                                                size_list(arms.clone()),
                                                                tab.clone(),
                                                                arms.clone(),
                                                            )),
                                                        ),
                                                        identity::<List<Lexeme>>(List::nil()),
                                                    )),
                                                )),
                                            ))
                                        } else {
                                            ts.clone()
                                        }
                                    }
                                    Option::Some((_, _)) => ts.clone(),
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                    _ => panic!("non-exhaustive match"),
                }
            } else {
                if (crate::Bytes::text_equal(
                    n.clone(),
                    identity::<List<u8>>(List::literal(b"let")),
                )) {
                    {
                        let (p, xs) = split_plain(
                            ty_sym(identity::<List<u8>>(List::literal(b"="))),
                            ys.clone(),
                        );
                        match (crate::Bytes::uncons(xs.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => ts.clone(),
                            Option::Some((y, ysa)) => {
                                let rhs = crate::runtime::Product_Type::fst_borrowed(&split_plain(
                                    ty_sym(identity::<List<u8>>(List::literal(b";"))),
                                    ysa.clone(),
                                ));
                                if (typed_input(tab.clone(), ps.clone(), rhs.clone())
                                    || <List<Lexeme> as Equal>::equal(p.clone(), rhs.clone()))
                                {
                                    identity::<List<Lexeme>>(List::cons(
                                        token_name(n.clone()),
                                        append(
                                            generated_pattern_tokens(
                                                ty_fuel(p.clone()),
                                                tab.clone(),
                                                p.clone(),
                                            ),
                                            identity::<List<Lexeme>>(List::cons(
                                                y.clone(),
                                                ysa.clone(),
                                            )),
                                        ),
                                    ))
                                } else {
                                    ts.clone()
                                }
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                } else {
                    ts.clone()
                }
            }
        }
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => ts.clone(),
        Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => ts.clone(),
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => ts.clone(),
        Option::Some((Lexeme::Group(_, _), _)) => ts.clone(),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn record_head(
    f: u64,
    fixed: bool,
    ret: Option<Ty>,
    heads: List<(u64, (u64, bool))>,
) -> List<(u64, (u64, bool))> {
    match (ret.clone()) {
        Option::<Ty>::None => heads.clone(),
        Option::Some(Ty::TyUnit) => heads.clone(),
        Option::Some(Ty::TyBool) => heads.clone(),
        Option::Some(Ty::TyInt(_)) => heads.clone(),
        Option::Some(Ty::TyBigInt) => heads.clone(),
        Option::Some(Ty::TyStr) => heads.clone(),
        Option::Some(Ty::TyNever) => heads.clone(),
        Option::Some(Ty::TyTuple(_)) => heads.clone(),
        Option::Some(Ty::TyRef(_, _, _)) => heads.clone(),
        Option::Some(Ty::TyBox(_)) => heads.clone(),
        Option::Some(Ty::TyRc(_)) => heads.clone(),
        Option::Some(Ty::TyDynFn(_, _)) => heads.clone(),
        Option::Some(Ty::TyPhantom(_)) => heads.clone(),
        Option::Some(Ty::TyAdt(PathRef::PathRef(listb, _), _)) => {
            match (crate::Bytes::uncons(listb.clone())) {
                Option::<(u64, List<u64>)>::None => heads.clone(),
                Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
                    Option::<(u64, List<u64>)>::None => identity::<List<(u64, (u64, bool))>>(
                        List::cons((f, (y, fixed)), heads.clone()),
                    ),
                    Option::Some((_, _)) => heads.clone(),
                    _ => panic!("non-exhaustive match"),
                },
                _ => panic!("non-exhaustive match"),
            }
        }
        Option::Some(Ty::TySlice(_)) => heads.clone(),
        Option::Some(Ty::TyArray(_, _)) => heads.clone(),
        Option::Some(Ty::TyVar(_)) => heads.clone(),
        Option::Some(Ty::TySelf) => heads.clone(),
        Option::Some(Ty::TyInfer) => heads.clone(),
        Option::Some(Ty::TyContainer(_, _, _)) => heads.clone(),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn generated_functions(
    heads: List<(u64, (u64, bool))>,
    fuel: BigInt,
    tab: Symtab,
    ts: List<Lexeme>,
) -> List<Lexeme> {
    if (fuel.clone() == BigInt::ZERO) {
        ts.clone()
    } else {
        match (crate::Bytes::uncons(ts.clone())) {
            Option::<(Lexeme, List<Lexeme>)>::None => identity::<List<Lexeme>>(List::nil()),
            Option::Some((y, ys)) => {
                let sub = ({
                    let tab_cap = tab.clone();
                    Rc::new(
                        move |hs: List<(u64, (u64, bool))>,
                              eta_arg: List<Lexeme>|
                              -> List<Lexeme> {
                            generated_functions(
                                hs.clone(),
                                match ((fuel.clone(), <BigInt as One>::one().clone())) {
                                    (m, n) => {
                                        if (m <= n) {
                                            BigInt::ZERO
                                        } else {
                                            m - n
                                        }
                                    }
                                },
                                tab_cap.clone(),
                                eta_arg.clone(),
                            )
                        },
                    )
                })
                    as Rc<dyn Fn(List<(u64, (u64, bool))>, List<Lexeme>) -> List<Lexeme>>;
                let decl = if (<Lexeme as Equal>::equal(
                    y.clone(),
                    token_name(identity::<List<u8>>(List::literal(b"fn"))),
                )) {
                    read_fn_sig(ty_fuel(ys.clone()), tab.clone(), ys.clone())
                } else {
                    Option::<(FnSig, List<Lexeme>)>::None
                };
                identity::<List<Lexeme>>(List::cons(
                    y.clone(),
                    match (decl.clone()) {
                        Option::<(FnSig, List<Lexeme>)>::None => (*sub)(heads.clone(), ys.clone()),
                        Option::Some((FnSig::FnSig(f, gs, params, ret, _), b)) => {
                            match (crate::Bytes::uncons(b.clone())) {
                                Option::<(Lexeme, List<Lexeme>)>::None => {
                                    (*sub)(heads.clone(), ys.clone())
                                }
                                Option::Some((Lexeme::Atom(_, _), _)) => {
                                    (*sub)(heads.clone(), ys.clone())
                                }
                                Option::Some((Lexeme::Group(Delim::Round, _), _)) => {
                                    (*sub)(heads.clone(), ys.clone())
                                }
                                Option::Some((Lexeme::Group(Delim::Square, _), _)) => {
                                    (*sub)(heads.clone(), ys.clone())
                                }
                                Option::Some((Lexeme::Group(Delim::Curly, p0), ysa)) => {
                                    let body = *p0;
                                    append(
                                        take(
                                            match ((
                                                size_list(ys.clone()).clone(),
                                                suc(size_list(ysa.clone())).clone(),
                                            )) {
                                                (m, n) => {
                                                    if (m <= n) {
                                                        BigInt::ZERO
                                                    } else {
                                                        m - n
                                                    }
                                                }
                                            },
                                            ys.clone(),
                                        ),
                                        identity::<List<Lexeme>>(List::cons(
                                            Lexeme::Group(
                                                Delim::Curly,
                                                Box::new(generated_body(
                                                    tab.clone(),
                                                    heads.clone(),
                                                    mapa(
                                                        Rc::new(move |a: (Pat, Ty)| -> Pat {
                                                            crate::runtime::Product_Type::fst_borrowed(&a.clone())
                                                        })
                                                            as Rc<dyn Fn((Pat, Ty)) -> Pat>,
                                                        params.clone(),
                                                    ),
                                                    body.clone(),
                                                )),
                                            ),
                                            (*sub)(
                                                record_head(
                                                    f.clone(),
                                                    match (crate::Bytes::uncons(gs.clone())) {
                                                        Option::<(Gparam, List<Gparam>)>::None => {
                                                            true
                                                        }
                                                        Option::Some((_, _)) => false,
                                                        _ => panic!("non-exhaustive match"),
                                                    },
                                                    ret.clone(),
                                                    heads.clone(),
                                                ),
                                                ysa.clone(),
                                            ),
                                        )),
                                    )
                                }
                                _ => panic!("non-exhaustive match"),
                            }
                        }
                        _ => panic!("non-exhaustive match"),
                    },
                ))
            }
            _ => panic!("non-exhaustive match"),
        }
    }
}

pub fn generated_sequence(fuel: BigInt, ts: List<Lexeme>) -> List<Lexeme> {
    if (fuel.clone() == BigInt::ZERO) {
        ts.clone()
    } else {
        {
            let sub = ({
                Rc::new(move |a: List<Lexeme>| -> List<Lexeme> {
                    generated_sequence(
                        match ((fuel.clone(), <BigInt as One>::one().clone())) {
                            (m, n) => {
                                if (m <= n) {
                                    BigInt::ZERO
                                } else {
                                    m - n
                                }
                            }
                        },
                        a.clone(),
                    )
                })
            }) as Rc<dyn Fn(List<Lexeme>) -> List<Lexeme>>;
            match (if (ty_starts(
                token_name(identity::<List<u8>>(List::literal(b"let"))),
                ts.clone(),
            )) {
                abort_tail(ts.clone())
            } else {
                Option::<List<Lexeme>>::None
            }) {
                Option::<List<Lexeme>>::None => match (generated_step(ts.clone())) {
                    Option::<(List<Lexeme>, List<Lexeme>)>::None => {
                        match (crate::Bytes::uncons(ts.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                identity::<List<Lexeme>>(List::nil())
                            }
                            Option::Some((y, ys)) => {
                                identity::<List<Lexeme>>(List::cons(y.clone(), (*sub)(ys.clone())))
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                    Option::Some((prefix, more)) => append(prefix.clone(), (*sub)(more.clone())),
                    _ => panic!("non-exhaustive match"),
                },
                Option::Some(result) => result.clone(),
                _ => panic!("non-exhaustive match"),
            }
        }
    }
}

pub fn generated_group(tab: Symtab, x1: Lexeme) -> Lexeme {
    crate::parser::generated_group_borrowed(&tab, x1)
}

pub(crate) fn generated_group_borrowed(tab: &Symtab, x1: Lexeme) -> Lexeme {
    match ((tab, x1)) {
        (_, Lexeme::Atom(kind, s)) => Lexeme::Atom(kind, s.clone()),
        (tab, Lexeme::Group(d, p0)) => {
            let ts = *p0;
            {
                let xs = mapa(
                    ({
                        let tab_cap = (*tab).clone();
                        Rc::new(move |a: Lexeme| -> Lexeme {
                            crate::parser::generated_group_borrowed(&tab_cap.clone(), a.clone())
                        })
                    }) as Rc<dyn Fn(Lexeme) -> Lexeme>,
                    ts.clone(),
                );
                Lexeme::Group(
                    d.clone(),
                    Box::new(
                        if (crate::parser::equal_delim_borrowed(&d, &Delim::Curly)) {
                            generated_sequence(
                                size_list(xs.clone()),
                                generated_functions(
                                    identity::<List<(u64, (u64, bool))>>(List::nil()),
                                    size_list(xs.clone()),
                                    (*tab).clone(),
                                    xs.clone(),
                                ),
                            )
                        } else {
                            xs.clone()
                        },
                    ),
                )
            }
        }
    }
}

pub fn token_source(x0: Lexeme) -> List<u8> {
    match (x0) {
        Lexeme::Atom(_, s) => append(s.clone(), identity::<List<u8>>(List::literal(b" "))),
        Lexeme::Group(d, p0) => {
            let ts = *p0;
            append(
                match (&d) {
                    Delim::Round => identity::<List<u8>>(List::literal(b"(")),
                    Delim::Square => identity::<List<u8>>(List::literal(b"[")),
                    Delim::Curly => identity::<List<u8>>(List::literal(b"{")),
                },
                append(
                    maps(
                        Rc::new(move |a: Lexeme| -> List<u8> { token_source(a.clone()) })
                            as Rc<dyn Fn(Lexeme) -> List<u8>>,
                        ts.clone(),
                    ),
                    append(
                        crate::parser::lx_close_borrowed(&d),
                        identity::<List<u8>>(List::literal(b" ")),
                    ),
                ),
            )
        }
    }
}

pub fn generated_tokens(tab: Symtab, ts: List<Lexeme>) -> Option<List<Lexeme>> {
    if (list_ex(
        Rc::new(move |s: List<u8>| -> bool {
            crate::Bytes::text_equal(s.clone(), identity::<List<u8>>(List::literal(b"while")))
                || (crate::Bytes::text_equal(
                    s.clone(),
                    identity::<List<u8>>(List::literal(b"let")),
                ) || (crate::Bytes::text_equal(
                    s.clone(),
                    identity::<List<u8>>(List::literal(b"match")),
                ) || crate::Bytes::text_equal(
                    s.clone(),
                    identity::<List<u8>>(List::literal(b"panic")),
                )))
        }) as Rc<dyn Fn(List<u8>) -> bool>,
        maps(
            Rc::new(move |a: Lexeme| -> List<List<u8>> { token_names(a.clone()) })
                as Rc<dyn Fn(Lexeme) -> List<List<u8>>>,
            ts.clone(),
        ),
    )) {
        bind(
            intern_tokens(tab.clone(), ts.clone()),
            ({
                let ts_cap = ts.clone();
                Rc::new(move |names: Symtab| -> Option<List<Lexeme>> {
                    {
                        let xs = generated_functions(
                            identity::<List<(u64, (u64, bool))>>(List::nil()),
                            size_list(ts_cap.clone()),
                            names.clone(),
                            mapa(
                                ({
                                    let names_cap = names.clone();
                                    Rc::new(move |a: Lexeme| -> Lexeme {
                                        crate::parser::generated_group_borrowed(
                                            &names_cap.clone(),
                                            a.clone(),
                                        )
                                    })
                                }) as Rc<dyn Fn(Lexeme) -> Lexeme>,
                                ts_cap.clone(),
                            ),
                        );
                        if (<List<Lexeme> as Equal>::equal(xs.clone(), ts_cap.clone())) {
                            Option::<List<Lexeme>>::None
                        } else {
                            lex_text(maps(
                                Rc::new(move |a: Lexeme| -> List<u8> { token_source(a.clone()) })
                                    as Rc<dyn Fn(Lexeme) -> List<u8>>,
                                xs.clone(),
                            ))
                        }
                    }
                })
            }) as Rc<dyn Fn(Symtab) -> Option<List<Lexeme>>>,
        )
    } else {
        Option::<List<Lexeme>>::None
    }
}

pub fn parse_tokens(tab: Symtab, tokens: List<Lexeme>) -> Option<(Symtab, Module)> {
    bind(
        intern_tokens(tab.clone(), tokens.clone()),
        ({
            let tokens_cap = tokens.clone();
            Rc::new(move |taba: Symtab| -> Option<(Symtab, Module)> {
                {
                    let fuel = suc(ty_fuel(tokens_cap.clone()));
                    bind(
                        read_module_items(
                            fuel.clone(),
                            ({
                                let tab_cap = taba.clone();
                                let fuel_cap = fuel.clone();
                                Rc::new(move |a: List<Lexeme>| -> Option<(Item, List<Lexeme>)> {
                                    read_item(fuel_cap.clone(), tab_cap.clone(), a.clone())
                                })
                            })
                                as Rc<dyn Fn(List<Lexeme>) -> Option<(Item, List<Lexeme>)>>,
                            tokens_cap.clone(),
                        ),
                        ({
                            let tab_cap = taba.clone();
                            Rc::new(move |items: List<Item>| -> Option<(Symtab, Module)> {
                                Option::Some((
                                    tab_cap.clone(),
                                    Module::Module(
                                        identity::<List<u64>>(List::nil()),
                                        items.clone(),
                                    ),
                                ))
                            })
                        })
                            as Rc<dyn Fn(List<Item>) -> Option<(Symtab, Module)>>,
                    )
                }
            })
        }) as Rc<dyn Fn(Symtab) -> Option<(Symtab, Module)>>,
    )
}

pub fn parse_text(tab: Symtab, source: List<u8>) -> Option<(Symtab, Module)> {
    crate::runtime::Option::bind_borrowed(
        &lex_text(source.clone()),
        ({
            let tab_cap = tab.clone();
            Rc::new(move |tokens: List<Lexeme>| -> Option<(Symtab, Module)> {
                match (parse_tokens(tab_cap.clone(), tokens.clone())) {
                    Option::<(Symtab, Module)>::None => bind(
                        generated_tokens(tab_cap.clone(), tokens.clone()),
                        ({
                            let tab_capa = tab_cap.clone();
                            Rc::new(move |a: List<Lexeme>| -> Option<(Symtab, Module)> {
                                parse_tokens(tab_capa.clone(), a.clone())
                            })
                        })
                            as Rc<dyn Fn(List<Lexeme>) -> Option<(Symtab, Module)>>,
                    ),
                    Option::Some(a) => Option::Some(a.clone()),
                    _ => panic!("non-exhaustive match"),
                }
            })
        }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Symtab, Module)>>,
    )
}

pub fn intern_path(x1ba: Symtab, xa: List<List<u8>>) -> Option<(Symtab, List<u64>)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(List<u8>, List<List<u8>>)>::None => {
            Option::Some((x1ba.clone(), identity::<List<u64>>(List::nil())))
        }
        Option::Some((y, ys)) => crate::runtime::Option::bind_borrowed(
            &intern(x1ba.clone(), y.clone()),
            ({
                let ys_cap = ys.clone();
                Rc::new(move |a: (Symtab, u64)| -> Option<(Symtab, List<u64>)> {
                    {
                        let (next, i) = a.clone();
                        crate::runtime::Option::bind_borrowed(
                            &intern_path(next.clone(), ys_cap.clone()),
                            ({
                                Rc::new(
                                    move |aa: (Symtab, List<u64>)| -> Option<(Symtab, List<u64>)> {
                                        {
                                            let (finala, path) = aa.clone();
                                            Option::Some((
                                                finala.clone(),
                                                identity::<List<u64>>(List::cons(i, path.clone())),
                                            ))
                                        }
                                    },
                                )
                            })
                                as Rc<dyn Fn((Symtab, List<u64>)) -> Option<(Symtab, List<u64>)>>,
                        )
                    }
                })
            }) as Rc<dyn Fn((Symtab, u64)) -> Option<(Symtab, List<u64>)>>,
        ),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn parse_module(tab: Symtab, source: List<u8>) -> Option<(Symtab, Module)> {
    parse_text(tab.clone(), source_chars(source.clone()))
}

pub fn parse_modules(
    x1ba: Symtab,
    xa: List<(List<List<u8>>, List<u8>)>,
) -> Option<(Symtab, List<Module>)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<((List<List<u8>>, List<u8>), List<(List<List<u8>>, List<u8>)>)>::None => {
            Option::Some((x1ba.clone(), identity::<List<Module>>(List::nil())))
        }
        Option::Some(((x4a, x3a), ys)) => crate::runtime::Option::bind_borrowed(
            &intern_path(x1ba.clone(), x4a.clone()),
            ({
                let ys_cap = ys.clone();
                let x3a_cap = x3a.clone();
                Rc::new(
                    move |a: (Symtab, List<u64>)| -> Option<(Symtab, List<Module>)> {
                        {
                            let (tab, path) = a.clone();
                            crate::runtime::Option::bind_borrowed(
                                &parse_module(tab.clone(), x3a_cap.clone()),
                                ({
                                    let path_cap = path.clone();
                                    let ys_capa = ys_cap.clone();
                                    Rc::new(move |aa: (Symtab, Module)| -> Option<(Symtab,
                          List<Module>)> {
                          {
                            let (names, parsed_module) = aa.clone();
                            crate::runtime::Option::bind_borrowed(&parse_modules(names.clone(),
                                ys_capa.clone()), ({
                                  let path_capa = path_cap.clone();
                                  let parsed_module_cap = parsed_module.clone();
                                  Rc::new(move |ab: (Symtab, List<Module>)| -> Option<(Symtab,
                                      List<Module>)> {
                                      {
                                        let (finala, modules) = ab.clone();
                                        Option::Some((finala.clone(), identity::<List<Module>>(List::cons({
                                            let Module::Module(_, ac) = parsed_module_cap.clone();
                                            Module::Module(path_capa.clone(), ac.clone())
                                            }, modules.clone()))))
                                      }
                                    })
                                }) as Rc<dyn Fn((Symtab, List<Module>)) -> Option<(Symtab,
                                List<Module>)>>)
                          }
                        })
                                })
                                    as Rc<
                                        dyn Fn((Symtab, Module)) -> Option<(Symtab, List<Module>)>,
                                    >,
                            )
                        }
                    },
                )
            }) as Rc<dyn Fn((Symtab, List<u64>)) -> Option<(Symtab, List<Module>)>>,
        ),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn parse_crate(sources: List<(List<List<u8>>, List<u8>)>) -> Option<Crate> {
    crate::runtime::Option::map_option_borrowed(
        Rc::new(move |a: (Symtab, List<Module>)| -> Crate {
            {
                let (aa, b) = a.clone();
                Crate::Crate(aa.clone(), b.clone())
            }
        }) as Rc<dyn Fn((Symtab, List<Module>)) -> Crate>,
        &parse_modules(initial_symtab(), sources.clone()),
    )
}

pub fn is_allow(x0: Attr) -> bool {
    crate::parser::is_allow_borrowed(&x0)
}

pub(crate) fn is_allow_borrowed(x0: &Attr) -> bool {
    match (x0) {
        Attr::Allow(_) => true,
        Attr::Derive(_) => false,
        Attr::Inline => false,
    }
}

pub fn read_vis(ts: List<Lexeme>) -> Option<(Vis, List<Lexeme>)> {
    if (ty_starts(
        token_name(identity::<List<u8>>(List::literal(b"pub"))),
        ts.clone(),
    )) {
        match (crate::Bytes::uncons(tl(ts.clone()))) {
            Option::<(Lexeme, List<Lexeme>)>::None => {
                Option::Some((Vis::Pub, identity::<List<Lexeme>>(List::nil())))
            }
            Option::Some((y, ys)) => {
                if (<Lexeme as Equal>::equal(
                    y.clone(),
                    Lexeme::Group(
                        Delim::Round,
                        Box::new(identity::<List<Lexeme>>(List::cons(
                            token_name(identity::<List<u8>>(List::literal(b"crate"))),
                            identity::<List<Lexeme>>(List::nil()),
                        ))),
                    ),
                )) {
                    Option::Some((Vis::PubCrate, ys.clone()))
                } else {
                    Option::Some((
                        Vis::Pub,
                        identity::<List<Lexeme>>(List::cons(y.clone(), ys.clone())),
                    ))
                }
            }
            _ => panic!("non-exhaustive match"),
        }
    } else {
        Option::Some((Vis::Priv, ts.clone()))
    }
}

pub fn read_lint_path(xa: List<Lexeme>) -> Option<List<List<u8>>> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => Option::<List<List<u8>>>::None,
        Option::Some((Lexeme::Atom(LexKind::NameTok, xda), ys)) => {
            match (crate::Bytes::uncons(ys.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => {
                    if (ty_ident(xda.clone())) {
                        Option::Some(identity::<List<List<u8>>>(List::cons(
                            xda.clone(),
                            identity::<List<List<u8>>>(List::nil()),
                        )))
                    } else {
                        Option::<List<List<u8>>>::None
                    }
                }
                Option::Some((Lexeme::Atom(LexKind::NameTok, _), _)) => {
                    Option::<List<List<u8>>>::None
                }
                Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
                    Option::<List<List<u8>>>::None
                }
                Option::Some((Lexeme::Atom(LexKind::PunctTok, x2a), ysa)) => {
                    if (ty_ident(xda.clone())
                        && crate::Bytes::text_equal(
                            x2a.clone(),
                            identity::<List<u8>>(List::literal(b"::")),
                        ))
                    {
                        crate::runtime::Option::map_option_borrowed(
                            ({
                                let xda_cap = xda.clone();
                                Rc::new(move |a: List<List<u8>>| -> List<List<u8>> {
                                    identity::<List<List<u8>>>(List::cons(
                                        xda_cap.clone(),
                                        a.clone(),
                                    ))
                                })
                            })
                                as Rc<dyn Fn(List<List<u8>>) -> List<List<u8>>>,
                            &read_lint_path(ysa.clone()),
                        )
                    } else {
                        Option::<List<List<u8>>>::None
                    }
                }
                Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                    Option::<List<List<u8>>>::None
                }
                Option::Some((Lexeme::Group(_, _), _)) => Option::<List<List<u8>>>::None,
                _ => panic!("non-exhaustive match"),
            }
        }
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => Option::<List<List<u8>>>::None,
        Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => Option::<List<List<u8>>>::None,
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => Option::<List<List<u8>>>::None,
        Option::Some((Lexeme::Group(_, _), _)) => Option::<List<List<u8>>>::None,
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_lint_settings(tokens: List<Lexeme>) -> Option<LintSettings> {
    let paths = Rc::new(move |a: List<List<Lexeme>>| -> Option<List<LintPath>> {
        ty_map_options(
            Rc::new(move |aa: List<Lexeme>| -> Option<LintPath> {
                (*comp(
                    Rc::new(move |ab: Option<List<List<u8>>>| -> Option<LintPath> {
                        crate::runtime::Option::map_option_borrowed(
                            Rc::new(move |ac: List<List<u8>>| -> LintPath {
                                LintPath::LintPath(ac.clone())
                            })
                                as Rc<dyn Fn(List<List<u8>>) -> LintPath>,
                            &ab.clone(),
                        )
                    })
                        as Rc<dyn Fn(Option<List<List<u8>>>) -> Option<LintPath>>,
                    Rc::new(move |ab: List<Lexeme>| -> Option<List<List<u8>>> {
                        read_lint_path(ab.clone())
                    }) as Rc<dyn Fn(List<Lexeme>) -> Option<List<List<u8>>>>,
                ))(aa.clone())
            }) as Rc<dyn Fn(List<Lexeme>) -> Option<LintPath>>,
            a.clone(),
        )
    }) as Rc<dyn Fn(List<List<Lexeme>>) -> Option<List<LintPath>>>;
    let args = ty_csv(tokens.clone());
    match (crate::Bytes::uncons(rev(args.clone()))) {
        Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => {
            crate::runtime::Option::map_option_borrowed(
                Rc::new(move |ps: List<LintPath>| -> LintSettings {
                    LintSettings::LintSettings(ps.clone(), Option::<List<u8>>::None)
                }) as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                &(*paths)(args.clone()),
            )
        }
        Option::Some((y, ys)) => match (crate::Bytes::uncons(y.clone())) {
            Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(
                Rc::new(move |ps: List<LintPath>| -> LintSettings {
                    LintSettings::LintSettings(ps.clone(), Option::<List<u8>>::None)
                }) as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                &(*paths)(args.clone()),
            ),
            Option::Some((Lexeme::Atom(LexKind::NameTok, n), ysa)) => {
                match (crate::Bytes::uncons(ysa.clone())) {
                    Option::<(Lexeme, List<Lexeme>)>::None => {
                        crate::runtime::Option::map_option_borrowed(
                            Rc::new(move |ps: List<LintPath>| -> LintSettings {
                                LintSettings::LintSettings(ps.clone(), Option::<List<u8>>::None)
                            })
                                as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                            &(*paths)(args.clone()),
                        )
                    }
                    Option::Some((Lexeme::Atom(LexKind::NameTok, _), _)) => {
                        crate::runtime::Option::map_option_borrowed(
                            Rc::new(move |ps: List<LintPath>| -> LintSettings {
                                LintSettings::LintSettings(ps.clone(), Option::<List<u8>>::None)
                            })
                                as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                            &(*paths)(args.clone()),
                        )
                    }
                    Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
                        crate::runtime::Option::map_option_borrowed(
                            Rc::new(move |ps: List<LintPath>| -> LintSettings {
                                LintSettings::LintSettings(ps.clone(), Option::<List<u8>>::None)
                            })
                                as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                            &(*paths)(args.clone()),
                        )
                    }
                    Option::Some((Lexeme::Atom(LexKind::PunctTok, sep), ysaa)) => {
                        match (crate::Bytes::uncons(ysaa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                crate::runtime::Option::map_option_borrowed(
                                    Rc::new(move |ps: List<LintPath>| -> LintSettings {
                                        LintSettings::LintSettings(
                                            ps.clone(),
                                            Option::<List<u8>>::None,
                                        )
                                    })
                                        as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                                    &(*paths)(args.clone()),
                                )
                            }
                            Option::Some((ya, ysab)) => {
                                match (crate::Bytes::uncons(ysab.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        if (crate::Bytes::text_equal(
                                            n.clone(),
                                            identity::<List<u8>>(List::literal(b"reason")),
                                        ) && crate::Bytes::text_equal(
                                            sep.clone(),
                                            identity::<List<u8>>(List::literal(b"=")),
                                        )) {
                                            match (read_lit(ya.clone())) {
                                                Option::<Lit>::None => Option::<LintSettings>::None,
                                                Option::Some(Lit::LUnit) => {
                                                    Option::<LintSettings>::None
                                                }
                                                Option::Some(Lit::LBool(_)) => {
                                                    Option::<LintSettings>::None
                                                }
                                                Option::Some(Lit::LInt(_, _)) => {
                                                    Option::<LintSettings>::None
                                                }
                                                Option::Some(Lit::LChar(_)) => {
                                                    Option::<LintSettings>::None
                                                }
                                                Option::Some(Lit::LByte(_)) => {
                                                    Option::<LintSettings>::None
                                                }
                                                Option::Some(Lit::LStr(msg)) => {
                                                    crate::runtime::Option::map_option_borrowed(
                                                        ({
                                                            let msg_cap = msg.clone();
                                                            Rc::new(move |ps: List<LintPath>| -> LintSettings {
                          LintSettings::LintSettings(ps.clone(), Option::Some(msg_cap.clone()))
                        })
                                                        })
                                                            as Rc<
                                                                dyn Fn(
                                                                    List<LintPath>,
                                                                )
                                                                    -> LintSettings,
                                                            >,
                                                        &(*paths)(rev(ys.clone())),
                                                    )
                                                }
                                                Option::Some(Lit::LByteStr(_)) => {
                                                    Option::<LintSettings>::None
                                                }
                                                _ => panic!("non-exhaustive match"),
                                            }
                                        } else {
                                            crate::runtime::Option::map_option_borrowed(
                                                Rc::new(move |ps: List<LintPath>| -> LintSettings {
                                                    LintSettings::LintSettings(
                                                        ps.clone(),
                                                        Option::<List<u8>>::None,
                                                    )
                                                })
                                                    as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                                                &(*paths)(args.clone()),
                                            )
                                        }
                                    }
                                    Option::Some((_, _)) => {
                                        crate::runtime::Option::map_option_borrowed(
                                            Rc::new(move |ps: List<LintPath>| -> LintSettings {
                                                LintSettings::LintSettings(
                                                    ps.clone(),
                                                    Option::<List<u8>>::None,
                                                )
                                            })
                                                as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                                            &(*paths)(args.clone()),
                                        )
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                    Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                        crate::runtime::Option::map_option_borrowed(
                            Rc::new(move |ps: List<LintPath>| -> LintSettings {
                                LintSettings::LintSettings(ps.clone(), Option::<List<u8>>::None)
                            })
                                as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                            &(*paths)(args.clone()),
                        )
                    }
                    Option::Some((Lexeme::Group(_, _), _)) => {
                        crate::runtime::Option::map_option_borrowed(
                            Rc::new(move |ps: List<LintPath>| -> LintSettings {
                                LintSettings::LintSettings(ps.clone(), Option::<List<u8>>::None)
                            })
                                as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                            &(*paths)(args.clone()),
                        )
                    }
                    _ => panic!("non-exhaustive match"),
                }
            }
            Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
                crate::runtime::Option::map_option_borrowed(
                    Rc::new(move |ps: List<LintPath>| -> LintSettings {
                        LintSettings::LintSettings(ps.clone(), Option::<List<u8>>::None)
                    }) as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                    &(*paths)(args.clone()),
                )
            }
            Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => {
                crate::runtime::Option::map_option_borrowed(
                    Rc::new(move |ps: List<LintPath>| -> LintSettings {
                        LintSettings::LintSettings(ps.clone(), Option::<List<u8>>::None)
                    }) as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                    &(*paths)(args.clone()),
                )
            }
            Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                crate::runtime::Option::map_option_borrowed(
                    Rc::new(move |ps: List<LintPath>| -> LintSettings {
                        LintSettings::LintSettings(ps.clone(), Option::<List<u8>>::None)
                    }) as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                    &(*paths)(args.clone()),
                )
            }
            Option::Some((Lexeme::Group(_, _), _)) => crate::runtime::Option::map_option_borrowed(
                Rc::new(move |ps: List<LintPath>| -> LintSettings {
                    LintSettings::LintSettings(ps.clone(), Option::<List<u8>>::None)
                }) as Rc<dyn Fn(List<LintPath>) -> LintSettings>,
                &(*paths)(args.clone()),
            ),
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_derive(ts: List<Lexeme>) -> Option<Derive> {
    match (crate::Bytes::uncons(ts.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => Option::<Derive>::None,
        Option::Some((Lexeme::Atom(LexKind::NameTok, s), ys)) => {
            match (crate::Bytes::uncons(ys.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => map_of(
                    identity::<List<(List<u8>, Derive)>>(List::cons(
                        (
                            identity::<List<u8>>(List::literal(b"Clone")),
                            Derive::DClone,
                        ),
                        identity::<List<(List<u8>, Derive)>>(List::cons(
                            (identity::<List<u8>>(List::literal(b"Copy")), Derive::DCopy),
                            identity::<List<(List<u8>, Derive)>>(List::cons(
                                (
                                    identity::<List<u8>>(List::literal(b"PartialEq")),
                                    Derive::DPartialEq,
                                ),
                                identity::<List<(List<u8>, Derive)>>(List::cons(
                                    (identity::<List<u8>>(List::literal(b"Eq")), Derive::DEq),
                                    identity::<List<(List<u8>, Derive)>>(List::cons(
                                        (
                                            identity::<List<u8>>(List::literal(b"Debug")),
                                            Derive::DDebug,
                                        ),
                                        identity::<List<(List<u8>, Derive)>>(List::nil()),
                                    )),
                                )),
                            )),
                        )),
                    )),
                    s.clone(),
                ),
                Option::Some((_, _)) => Option::<Derive>::None,
                _ => panic!("non-exhaustive match"),
            }
        }
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => Option::<Derive>::None,
        Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => Option::<Derive>::None,
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => Option::<Derive>::None,
        Option::Some((Lexeme::Group(_, _), _)) => Option::<Derive>::None,
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_attr(ts: List<Lexeme>) -> Option<Attr> {
    match (crate::Bytes::uncons(ts.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => Option::<Attr>::None,
        Option::Some((Lexeme::Atom(LexKind::NameTok, s), ys)) => {
            match (crate::Bytes::uncons(ys.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => {
                    if (crate::Bytes::text_equal(
                        s.clone(),
                        identity::<List<u8>>(List::literal(b"inline")),
                    )) {
                        Option::Some(Attr::Inline)
                    } else {
                        Option::<Attr>::None
                    }
                }
                Option::Some((Lexeme::Atom(_, _), _)) => Option::<Attr>::None,
                Option::Some((Lexeme::Group(Delim::Round, p0), ysa)) => {
                    let args = *p0;
                    match (crate::Bytes::uncons(ysa.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => {
                            if (crate::Bytes::text_equal(
                                s.clone(),
                                identity::<List<u8>>(List::literal(b"derive")),
                            )) {
                                crate::runtime::Option::map_option_borrowed(
                                    Rc::new(move |a: List<Derive>| -> Attr {
                                        Attr::Derive(a.clone())
                                    })
                                        as Rc<dyn Fn(List<Derive>) -> Attr>,
                                    &ty_map_options(
                                        Rc::new(move |a: List<Lexeme>| -> Option<Derive> {
                                            read_derive(a.clone())
                                        })
                                            as Rc<dyn Fn(List<Lexeme>) -> Option<Derive>>,
                                        ty_csv(args.clone()),
                                    ),
                                )
                            } else {
                                if (crate::Bytes::text_equal(
                                    s.clone(),
                                    identity::<List<u8>>(List::literal(b"allow")),
                                )) {
                                    crate::runtime::Option::map_option_borrowed(
                                        Rc::new(move |a: LintSettings| -> Attr {
                                            Attr::Allow(a.clone())
                                        })
                                            as Rc<dyn Fn(LintSettings) -> Attr>,
                                        &read_lint_settings(args.clone()),
                                    )
                                } else {
                                    Option::<Attr>::None
                                }
                            }
                        }
                        Option::Some((_, _)) => Option::<Attr>::None,
                        _ => panic!("non-exhaustive match"),
                    }
                }
                Option::Some((Lexeme::Group(Delim::Square, _), _)) => Option::<Attr>::None,
                Option::Some((Lexeme::Group(Delim::Curly, _), _)) => Option::<Attr>::None,
                _ => panic!("non-exhaustive match"),
            }
        }
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => Option::<Attr>::None,
        Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => Option::<Attr>::None,
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => Option::<Attr>::None,
        Option::Some((Lexeme::Group(_, _), _)) => Option::<Attr>::None,
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_trait_method(
    fuel: BigInt,
    tab: Symtab,
    ts: List<Lexeme>,
) -> Option<(FnSig, List<Lexeme>)> {
    crate::runtime::Option::bind_borrowed(
        &after_token(
            token_name(identity::<List<u8>>(List::literal(b"fn"))),
            ts.clone(),
        ),
        ({
            let tab_cap = tab.clone();
            Rc::new(move |rhs: List<Lexeme>| -> Option<(FnSig, List<Lexeme>)> {
                crate::runtime::Option::bind_borrowed(
                    &read_fn_sig(fuel.clone(), tab_cap.clone(), rhs.clone()),
                    Rc::new(
                        move |a: (FnSig, List<Lexeme>)| -> Option<(FnSig, List<Lexeme>)> {
                            {
                                let (siga, tail) = a.clone();
                                crate::runtime::Option::map_option_borrowed(
                                    ({
                                        let sig_cap = siga.clone();
                                        Rc::new(move |aa: List<Lexeme>| -> (FnSig, List<Lexeme>) {
                                            (sig_cap.clone(), aa.clone())
                                        })
                                    })
                                        as Rc<dyn Fn(List<Lexeme>) -> (FnSig, List<Lexeme>)>,
                                    &after_token(
                                        ty_sym(identity::<List<u8>>(List::literal(b";"))),
                                        tail.clone(),
                                    ),
                                )
                            }
                        },
                    )
                        as Rc<dyn Fn((FnSig, List<Lexeme>)) -> Option<(FnSig, List<Lexeme>)>>,
                )
            })
        }) as Rc<dyn Fn(List<Lexeme>) -> Option<(FnSig, List<Lexeme>)>>,
    )
}

pub fn read_module_lints(xa: List<Lexeme>) -> Option<(List<LintSettings>, List<Lexeme>)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => Option::Some((
            identity::<List<LintSettings>>(List::nil()),
            identity::<List<Lexeme>>(List::nil()),
        )),
        Option::Some((Lexeme::Atom(LexKind::NameTok, x4a), ys)) => Option::Some((
            identity::<List<LintSettings>>(List::nil()),
            identity::<List<Lexeme>>(List::cons(
                Lexeme::Atom(LexKind::NameTok, x4a.clone()),
                ys.clone(),
            )),
        )),
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, x4a), ys)) => Option::Some((
            identity::<List<LintSettings>>(List::nil()),
            identity::<List<Lexeme>>(List::cons(
                Lexeme::Atom(LexKind::LiteralTok, x4a.clone()),
                ys.clone(),
            )),
        )),
        Option::Some((Lexeme::Atom(LexKind::PunctTok, x4a), ys)) => {
            match (crate::Bytes::uncons(ys.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => Option::Some((
                    identity::<List<LintSettings>>(List::nil()),
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                        identity::<List<Lexeme>>(List::nil()),
                    )),
                )),
                Option::Some((Lexeme::Atom(LexKind::NameTok, x3a), ysa)) => Option::Some((
                    identity::<List<LintSettings>>(List::nil()),
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                        identity::<List<Lexeme>>(List::cons(
                            Lexeme::Atom(LexKind::NameTok, x3a.clone()),
                            ysa.clone(),
                        )),
                    )),
                )),
                Option::Some((Lexeme::Atom(LexKind::LiteralTok, x3a), ysa)) => Option::Some((
                    identity::<List<LintSettings>>(List::nil()),
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                        identity::<List<Lexeme>>(List::cons(
                            Lexeme::Atom(LexKind::LiteralTok, x3a.clone()),
                            ysa.clone(),
                        )),
                    )),
                )),
                Option::Some((Lexeme::Atom(LexKind::PunctTok, x3a), ysa)) => {
                    match (crate::Bytes::uncons(ysa.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => Option::Some((
                            identity::<List<LintSettings>>(List::nil()),
                            identity::<List<Lexeme>>(List::cons(
                                Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                                identity::<List<Lexeme>>(List::cons(
                                    Lexeme::Atom(LexKind::PunctTok, x3a.clone()),
                                    identity::<List<Lexeme>>(List::nil()),
                                )),
                            )),
                        )),
                        Option::Some((Lexeme::Atom(x3ga, x2ka), ysb)) => Option::Some((
                            identity::<List<LintSettings>>(List::nil()),
                            identity::<List<Lexeme>>(List::cons(
                                Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                                identity::<List<Lexeme>>(List::cons(
                                    Lexeme::Atom(LexKind::PunctTok, x3a.clone()),
                                    identity::<List<Lexeme>>(List::cons(
                                        Lexeme::Atom(x3ga, x2ka.clone()),
                                        ysb.clone(),
                                    )),
                                )),
                            )),
                        )),
                        Option::Some((Lexeme::Group(Delim::Round, p0), ysb)) => {
                            let x2a = *p0;
                            Option::Some((
                                identity::<List<LintSettings>>(List::nil()),
                                identity::<List<Lexeme>>(List::cons(
                                    Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                                    identity::<List<Lexeme>>(List::cons(
                                        Lexeme::Atom(LexKind::PunctTok, x3a.clone()),
                                        identity::<List<Lexeme>>(List::cons(
                                            Lexeme::Group(Delim::Round, Box::new(x2a.clone())),
                                            ysb.clone(),
                                        )),
                                    )),
                                )),
                            ))
                        }
                        Option::Some((Lexeme::Group(Delim::Square, p0), ysb)) => {
                            let x2a = *p0;
                            if (crate::Bytes::text_equal(
                                x4a.clone(),
                                identity::<List<u8>>(List::literal(b"#")),
                            ) && crate::Bytes::text_equal(
                                x3a.clone(),
                                identity::<List<u8>>(List::literal(b"!")),
                            )) {
                                match (read_attr(x2a.clone())) {
                                    Option::<Attr>::None => {
                                        Option::<(List<LintSettings>, List<Lexeme>)>::None
                                    }
                                    Option::Some(Attr::Derive(_)) => {
                                        Option::<(List<LintSettings>, List<Lexeme>)>::None
                                    }
                                    Option::Some(Attr::Inline) => {
                                        Option::<(List<LintSettings>, List<Lexeme>)>::None
                                    }
                                    Option::Some(Attr::Allow(args)) => {
                                        crate::runtime::Option::map_option_borrowed(
                                            ({
                                                let args_cap = args.clone();
                                                Rc::new(move |a: (List<LintSettings>, List<Lexeme>)| -> (List<LintSettings>,
                        List<Lexeme>) {
                        apfst(({
                              let args_capa = args_cap.clone();
                              Rc::new(move |aa: List<LintSettings>| -> List<LintSettings> {
                                  identity::<List<LintSettings>>(List::cons(args_capa.clone(),
                                      aa.clone()))
                                })
                            }) as Rc<dyn Fn(List<LintSettings>) -> List<LintSettings>>,
                          a.clone())
                      })
                                            })
                                                as Rc<
                                                    dyn Fn(
                                                        (List<LintSettings>, List<Lexeme>),
                                                    )
                                                        -> (List<LintSettings>, List<Lexeme>),
                                                >,
                                            &read_module_lints(ysb.clone()),
                                        )
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            } else {
                                Option::Some((
                                    identity::<List<LintSettings>>(List::nil()),
                                    identity::<List<Lexeme>>(List::cons(
                                        Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                                        identity::<List<Lexeme>>(List::cons(
                                            Lexeme::Atom(LexKind::PunctTok, x3a.clone()),
                                            identity::<List<Lexeme>>(List::cons(
                                                Lexeme::Group(Delim::Square, Box::new(x2a.clone())),
                                                ysb.clone(),
                                            )),
                                        )),
                                    )),
                                ))
                            }
                        }
                        Option::Some((Lexeme::Group(Delim::Curly, p0), ysb)) => {
                            let x2a = *p0;
                            Option::Some((
                                identity::<List<LintSettings>>(List::nil()),
                                identity::<List<Lexeme>>(List::cons(
                                    Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                                    identity::<List<Lexeme>>(List::cons(
                                        Lexeme::Atom(LexKind::PunctTok, x3a.clone()),
                                        identity::<List<Lexeme>>(List::cons(
                                            Lexeme::Group(Delim::Curly, Box::new(x2a.clone())),
                                            ysb.clone(),
                                        )),
                                    )),
                                )),
                            ))
                        }
                        _ => panic!("non-exhaustive match"),
                    }
                }
                Option::Some((Lexeme::Atom(LexKind::CommentTok, x3a), ysa)) => Option::Some((
                    identity::<List<LintSettings>>(List::nil()),
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                        identity::<List<Lexeme>>(List::cons(
                            Lexeme::Atom(LexKind::CommentTok, x3a.clone()),
                            ysa.clone(),
                        )),
                    )),
                )),
                Option::Some((Lexeme::Group(x3fa, p0), ysa)) => {
                    let x2ia = *p0;
                    Option::Some((
                        identity::<List<LintSettings>>(List::nil()),
                        identity::<List<Lexeme>>(List::cons(
                            Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                            identity::<List<Lexeme>>(List::cons(
                                Lexeme::Group(x3fa, Box::new(x2ia.clone())),
                                ysa.clone(),
                            )),
                        )),
                    ))
                }
                _ => panic!("non-exhaustive match"),
            }
        }
        Option::Some((Lexeme::Atom(LexKind::CommentTok, x4a), ys)) => Option::Some((
            identity::<List<LintSettings>>(List::nil()),
            identity::<List<Lexeme>>(List::cons(
                Lexeme::Atom(LexKind::CommentTok, x4a.clone()),
                ys.clone(),
            )),
        )),
        Option::Some((Lexeme::Group(x3ba, p0), ys)) => {
            let x2ea = *p0;
            Option::Some((
                identity::<List<LintSettings>>(List::nil()),
                identity::<List<Lexeme>>(List::cons(
                    Lexeme::Group(x3ba, Box::new(x2ea.clone())),
                    ys.clone(),
                )),
            ))
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_many<A>(
    fuel: BigInt,
    f: Rc<dyn Fn(List<Lexeme>) -> Option<(A, List<Lexeme>)>>,
    ts: List<Lexeme>,
) -> Option<List<A>>
where
    A: Clone + 'static,
{
    if (fuel.clone() == BigInt::ZERO) {
        if (null(ts.clone())) {
            Option::Some(identity::<List<A>>(List::nil()))
        } else {
            Option::<List<A>>::None
        }
    } else {
        if (null(ts.clone())) {
            Option::Some(identity::<List<A>>(List::nil()))
        } else {
            bind(
                (*f)(ts.clone()),
                ({
                    let f_cap = f.clone();
                    Rc::new(move |a: (A, List<Lexeme>)| -> Option<List<A>> {
                        {
                            let (value, rest) = a.clone();
                            crate::runtime::Option::map_option_borrowed(
                                ({
                                    let value_cap = value.clone();
                                    Rc::new(move |aa: List<A>| -> List<A> {
                                        identity::<List<A>>(List::cons(
                                            value_cap.clone(),
                                            aa.clone(),
                                        ))
                                    })
                                })
                                    as Rc<dyn Fn(List<A>) -> List<A>>,
                                &read_many(
                                    match ((fuel.clone(), <BigInt as One>::one().clone())) {
                                        (m, n) => {
                                            if (m <= n) {
                                                BigInt::ZERO
                                            } else {
                                                m - n
                                            }
                                        }
                                    },
                                    f_cap.clone(),
                                    rest.clone(),
                                ),
                            )
                        }
                    })
                }) as Rc<dyn Fn((A, List<Lexeme>)) -> Option<List<A>>>,
            )
        }
    }
}

pub fn read_module_items(
    fuel: BigInt,
    read: Rc<dyn Fn(List<Lexeme>) -> Option<(Item, List<Lexeme>)>>,
    ts: List<Lexeme>,
) -> Option<List<Item>> {
    crate::runtime::Option::bind_borrowed(
        &read_module_lints(ts.clone()),
        ({
            Rc::new(
                move |a: (List<LintSettings>, List<Lexeme>)| -> Option<List<Item>> {
                    {
                        let (attrs, rest) = a.clone();
                        crate::runtime::Option::bind_borrowed(
                            &read_many(fuel.clone(), read.clone(), rest.clone()),
                            ({
                                let attrs_cap = attrs.clone();
                                Rc::new(move |items: List<Item>| -> Option<List<Item>> {
                                    Option::Some(if (null(attrs_cap.clone())) {
                                        items.clone()
                                    } else {
                                        identity::<List<Item>>(List::cons(
                                            Item::IModuleLints(
                                                attrs_cap.clone(),
                                                Box::new(items.clone()),
                                            ),
                                            identity::<List<Item>>(List::nil()),
                                        ))
                                    })
                                })
                            })
                                as Rc<dyn Fn(List<Item>) -> Option<List<Item>>>,
                        )
                    }
                },
            )
        }) as Rc<dyn Fn((List<LintSettings>, List<Lexeme>)) -> Option<List<Item>>>,
    )
}

pub fn attributed_item(attrs: List<Attr>, i: Item) -> Item {
    if (null(attrs.clone())) {
        i.clone()
    } else {
        Item::IAttributed(attrs.clone(), Box::new(i.clone()))
    }
}

pub fn read_impl_head(
    fuel: BigInt,
    tab: Symtab,
    ts: List<Lexeme>,
) -> Option<((Option<List<u64>>, Ty), List<Lexeme>)> {
    bind(
        read_type(fuel.clone(), tab.clone(), ts.clone()),
        ({
            let tab_cap = tab.clone();
            Rc::new(
                move |a: (Ty, List<Lexeme>)| -> Option<((Option<List<u64>>, Ty), List<Lexeme>)> {
                    {
                        let (t, after) = a.clone();
                        if (ty_starts(
                            token_name(identity::<List<u8>>(List::literal(b"for"))),
                            after.clone(),
                        )) {
                            match (t.clone()) {
                                Ty::TyUnit => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyBool => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyInt(_) => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyBigInt => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyStr => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyNever => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyTuple(_) => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyRef(_, _, _) => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyBox(_) => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyRc(_) => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyDynFn(_, _) => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyPhantom(_) => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyAdt(p, p0) => {
                                    let xs = *p0;
                                    match (crate::Bytes::uncons(xs.clone())) {
                                        Option::<(Ty, List<Ty>)>::None => {
                                            crate::runtime::Option::map_option_borrowed(
                                                ({
                                                    let p_cap = p.clone();
                                                    Rc::new(move |aa: (Ty, List<Lexeme>)| -> ((Option<List<u64>>,
                                  Ty), List<Lexeme>) {
                                apfst(({
                                      let p_capa = p_cap.clone();
                                      Rc::new(move |ab: Ty| -> (Option<List<u64>>, Ty) {
                                          (Option::Some(crate::util::written_path_borrowed(&p_capa.clone())),
                                            ab.clone())
                                        })
                                    }) as Rc<dyn Fn(Ty) -> (Option<List<u64>>, Ty)>, aa.clone())
                              })
                                                })
                                                    as Rc<
                                                        dyn Fn(
                                                            (Ty, List<Lexeme>),
                                                        )
                                                            -> (
                                                            (Option<List<u64>>, Ty),
                                                            List<Lexeme>,
                                                        ),
                                                    >,
                                                &read_type(
                                                    fuel.clone(),
                                                    tab_cap.clone(),
                                                    tl(after.clone()),
                                                ),
                                            )
                                        }
                                        Option::Some((_, _)) => {
                                            Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                        }
                                        _ => panic!("non-exhaustive match"),
                                    }
                                }
                                Ty::TySlice(_) => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyArray(_, _) => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyVar(_) => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TySelf => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyInfer => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                                Ty::TyContainer(_, _, _) => {
                                    Option::<((Option<List<u64>>, Ty), List<Lexeme>)>::None
                                }
                            }
                        } else {
                            Option::Some(((Option::<List<u64>>::None, t.clone()), after.clone()))
                        }
                    }
                },
            )
        })
            as Rc<dyn Fn((Ty, List<Lexeme>)) -> Option<((Option<List<u64>>, Ty), List<Lexeme>)>>,
    )
}

pub fn read_use_tree(
    fuel: BigInt,
    tab: Symtab,
    ts: List<Lexeme>,
) -> Option<(UseTree, List<Lexeme>)> {
    if (fuel.clone() == BigInt::ZERO) {
        Option::<(UseTree, List<Lexeme>)>::None
    } else {
        match (crate::Bytes::uncons(ts.clone())) {
            Option::<(Lexeme, List<Lexeme>)>::None => Option::<(UseTree, List<Lexeme>)>::None,
            Option::Some((Lexeme::Atom(LexKind::NameTok, s), ys)) => {
                if (ty_ident(s.clone())) {
                    bind(
                        symbol(tab.clone(), s.clone()),
                        ({
                            let tab_cap = tab.clone();
                            let fuel_cap = fuel;
                            let ys_cap = ys.clone();
                            Rc::new(move |n: u64| -> Option<(UseTree, List<Lexeme>)> {
                                if (ty_starts(
                                    ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                    ys_cap.clone(),
                                )) {
                                    crate::runtime::Option::map_option_borrowed(
                                        ({
                                            Rc::new(move |a: (UseTree, List<Lexeme>)| -> (UseTree,
                              List<Lexeme>) {
                              apfst(({
                                    Rc::new(move |aa: UseTree| -> UseTree {
                                        UseTree::UPath(n, Box::new(aa.clone()))
                                      })
                                  }) as Rc<dyn Fn(UseTree) -> UseTree>, a.clone())
                            })
                                        })
                                            as Rc<
                                                dyn Fn(
                                                    (UseTree, List<Lexeme>),
                                                )
                                                    -> (UseTree, List<Lexeme>),
                                            >,
                                        &read_use_tree(
                                            match ((
                                                fuel_cap.clone(),
                                                <BigInt as One>::one().clone(),
                                            )) {
                                                (m, n) => {
                                                    if (m <= n) {
                                                        BigInt::ZERO
                                                    } else {
                                                        m - n
                                                    }
                                                }
                                            },
                                            tab_cap.clone(),
                                            tl(ys_cap.clone()),
                                        ),
                                    )
                                } else {
                                    if (ty_starts(
                                        token_name(identity::<List<u8>>(List::literal(b"as"))),
                                        ys_cap.clone(),
                                    )) {
                                        crate::runtime::Option::map_option_borrowed(
                                            ({
                                                Rc::new(move |a: (u64, List<Lexeme>)| -> (UseTree, List<Lexeme>) {
                                apfst(({
                                      Rc::new(move |aa: u64| -> UseTree {
                                          UseTree::URename(n, aa)
                                        })
                                    }) as Rc<dyn Fn(u64) -> UseTree>, a.clone())
                              })
                                            })
                                                as Rc<
                                                    dyn Fn(
                                                        (u64, List<Lexeme>),
                                                    )
                                                        -> (UseTree, List<Lexeme>),
                                                >,
                                            &take_name(tab_cap.clone(), tl(ys_cap.clone())),
                                        )
                                    } else {
                                        Option::Some((UseTree::UName(n), ys_cap.clone()))
                                    }
                                }
                            })
                        })
                            as Rc<dyn Fn(u64) -> Option<(UseTree, List<Lexeme>)>>,
                    )
                } else {
                    Option::<(UseTree, List<Lexeme>)>::None
                }
            }
            Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
                Option::<(UseTree, List<Lexeme>)>::None
            }
            Option::Some((Lexeme::Atom(LexKind::PunctTok, s), ys)) => {
                if (crate::Bytes::text_equal(s.clone(), identity::<List<u8>>(List::literal(b"*"))))
                {
                    Option::Some((UseTree::UGlob, ys.clone()))
                } else {
                    if (crate::Bytes::text_equal(
                        s.clone(),
                        identity::<List<u8>>(List::literal(b"::")),
                    )) {
                        bind(
                            symbol(tab.clone(), identity::<List<u8>>(List::nil())),
                            ({
                                let ys_cap = ys.clone();
                                let tab_cap = tab.clone();
                                Rc::new(move |root: u64| -> Option<(UseTree, List<Lexeme>)> {
                                    crate::runtime::Option::map_option_borrowed(
                                        ({
                                            Rc::new(move |a: (UseTree, List<Lexeme>)| -> (UseTree,
                              List<Lexeme>) {
                              apfst(({
                                    Rc::new(move |aa: UseTree| -> UseTree {
                                        UseTree::UPath(root, Box::new(aa.clone()))
                                      })
                                  }) as Rc<dyn Fn(UseTree) -> UseTree>, a.clone())
                            })
                                        })
                                            as Rc<
                                                dyn Fn(
                                                    (UseTree, List<Lexeme>),
                                                )
                                                    -> (UseTree, List<Lexeme>),
                                            >,
                                        &read_use_tree(
                                            match ((fuel.clone(), <BigInt as One>::one().clone())) {
                                                (m, n) => {
                                                    if (m <= n) {
                                                        BigInt::ZERO
                                                    } else {
                                                        m - n
                                                    }
                                                }
                                            },
                                            tab_cap.clone(),
                                            ys_cap.clone(),
                                        ),
                                    )
                                })
                            })
                                as Rc<dyn Fn(u64) -> Option<(UseTree, List<Lexeme>)>>,
                        )
                    } else {
                        Option::<(UseTree, List<Lexeme>)>::None
                    }
                }
            }
            Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                Option::<(UseTree, List<Lexeme>)>::None
            }
            Option::Some((Lexeme::Group(Delim::Round, _), _)) => {
                Option::<(UseTree, List<Lexeme>)>::None
            }
            Option::Some((Lexeme::Group(Delim::Square, _), _)) => {
                Option::<(UseTree, List<Lexeme>)>::None
            }
            Option::Some((Lexeme::Group(Delim::Curly, p0), ys)) => {
                let body = *p0;
                crate::runtime::Option::map_option_borrowed(
                    ({
                        let ys_cap = ys.clone();
                        Rc::new(move |trees: List<UseTree>| -> (UseTree, List<Lexeme>) {
                            (UseTree::UGroup(Box::new(trees.clone())), ys_cap.clone())
                        })
                    }) as Rc<dyn Fn(List<UseTree>) -> (UseTree, List<Lexeme>)>,
                    &ty_map_options(
                        ({
                            let tab_cap = tab.clone();
                            Rc::new(move |a: List<Lexeme>| -> Option<UseTree> {
                                whole(
                                    ({
                                        let tab_capa = tab_cap.clone();
                                        let fuel_capa = fuel.clone();
                                        Rc::new(move |aa: List<Lexeme>| -> Option<(UseTree, List<Lexeme>)> {
                              read_use_tree(match ((fuel_capa.clone(), <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, tab_capa.clone(), aa.clone())
                            })
                                    })
                                        as Rc<
                                            dyn Fn(List<Lexeme>) -> Option<(UseTree, List<Lexeme>)>,
                                        >,
                                    a.clone(),
                                )
                            })
                        }) as Rc<dyn Fn(List<Lexeme>) -> Option<UseTree>>,
                        ty_csv(body.clone()),
                    ),
                )
            }
            _ => panic!("non-exhaustive match"),
        }
    }
}

pub fn tuple_field(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<(Vis, Ty)> {
    crate::runtime::Option::bind_borrowed(
        &read_vis(ts.clone()),
        ({
            let tab_cap = tab.clone();
            Rc::new(move |a: (Vis, List<Lexeme>)| -> Option<(Vis, Ty)> {
                {
                    let (visibility, rest) = a.clone();
                    crate::runtime::Option::map_option_borrowed(
                        ({
                            let visibility_cap = visibility.clone();
                            Rc::new(move |aa: Ty| -> (Vis, Ty) {
                                (visibility_cap.clone(), aa.clone())
                            })
                        }) as Rc<dyn Fn(Ty) -> (Vis, Ty)>,
                        &whole(
                            ({
                                let tab_capa = tab_cap.clone();
                                let fuel_capa = fuel.clone();
                                Rc::new(move |aa: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                    read_type(fuel_capa.clone(), tab_capa.clone(), aa.clone())
                                })
                            })
                                as Rc<dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>>,
                            rest.clone(),
                        ),
                    )
                }
            })
        }) as Rc<dyn Fn((Vis, List<Lexeme>)) -> Option<(Vis, Ty)>>,
    )
}

pub fn named_field(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<(Vis, (u64, Ty))> {
    crate::runtime::Option::bind_borrowed(
        &read_vis(ts.clone()),
        ({
            let fuel_cap = fuel;
            let tab_cap = tab.clone();
            Rc::new(move |a: (Vis, List<Lexeme>)| -> Option<(Vis, (u64, Ty))> {
                {
                    let (visibility, rest) = a.clone();
                    bind(
                        take_name(tab_cap.clone(), rest.clone()),
                        ({
                            let tab_capa = tab_cap.clone();
                            let fuel_capa = fuel_cap.clone();
                            let visibility_cap = visibility.clone();
                            Rc::new(move |aa: (u64, List<Lexeme>)| -> Option<(Vis, (u64, Ty))> {
                                {
                                    let (n, after) = aa.clone();
                                    crate::runtime::Option::bind_borrowed(
                                        &after_token(
                                            ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            after.clone(),
                                        ),
                                        ({
                                            let tab_capb = tab_capa.clone();
                                            let fuel_capb = fuel_capa.clone();
                                            let n_cap = n;
                                            let visibility_capa = visibility_cap.clone();
                                            Rc::new(move |body: List<Lexeme>| -> Option<(Vis, (u64,
                                      Ty))> {
                                    crate::runtime::Option::map_option_borrowed(({
                                          let n_capa = n_cap;
                                          let visibility_capb = visibility_capa.clone();
                                          Rc::new(move |t: Ty| -> (Vis, (u64, Ty)) {
                                            (visibility_capb.clone(), (n_capa, t.clone()))
                                            })
                                        }) as Rc<dyn Fn(Ty) -> (Vis, (u64, Ty))>, &whole(({
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            Rc::new(move |ab: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                            read_type(fuel_capc.clone(), tab_capc.clone(), ab.clone())
                                            })
                                          }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>>,
                                        body.clone()))
                                  })
                                        })
                                            as Rc<dyn Fn(List<Lexeme>) -> Option<(Vis, (u64, Ty))>>,
                                    )
                                }
                            })
                        })
                            as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(Vis, (u64, Ty))>>,
                    )
                }
            })
        }) as Rc<dyn Fn((Vis, List<Lexeme>)) -> Option<(Vis, (u64, Ty))>>,
    )
}

pub fn read_fields(x1fa: BigInt, x2fa: Symtab, xa: List<Lexeme>) -> Option<(Fields, List<Lexeme>)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => {
            Option::Some((Fields::FUnit, identity::<List<Lexeme>>(List::nil())))
        }
        Option::Some((Lexeme::Atom(x5a, x4ca), ys)) => Option::Some((
            Fields::FUnit,
            identity::<List<Lexeme>>(List::cons(Lexeme::Atom(x5a, x4ca.clone()), ys.clone())),
        )),
        Option::Some((Lexeme::Group(Delim::Round, p0), ys)) => {
            let x4a = *p0;
            crate::runtime::Option::map_option_borrowed(
                ({
                    let ys_cap = ys.clone();
                    Rc::new(move |fs: List<(Vis, Ty)>| -> (Fields, List<Lexeme>) {
                        (Fields::FTuple(fs.clone()), ys_cap.clone())
                    })
                }) as Rc<dyn Fn(List<(Vis, Ty)>) -> (Fields, List<Lexeme>)>,
                &ty_map_options(
                    ({
                        let x2fa_cap = x2fa.clone();
                        Rc::new(move |a: List<Lexeme>| -> Option<(Vis, Ty)> {
                            tuple_field(x1fa.clone(), x2fa_cap.clone(), a.clone())
                        })
                    }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Vis, Ty)>>,
                    ty_csv(x4a.clone()),
                ),
            )
        }
        Option::Some((Lexeme::Group(Delim::Square, p0), ys)) => {
            let x4a = *p0;
            Option::Some((
                Fields::FUnit,
                identity::<List<Lexeme>>(List::cons(
                    Lexeme::Group(Delim::Square, Box::new(x4a.clone())),
                    ys.clone(),
                )),
            ))
        }
        Option::Some((Lexeme::Group(Delim::Curly, p0), ys)) => {
            let x4a = *p0;
            crate::runtime::Option::map_option_borrowed(
                ({
                    let ys_cap = ys.clone();
                    Rc::new(
                        move |fs: List<(Vis, (u64, Ty))>| -> (Fields, List<Lexeme>) {
                            (Fields::FNamed(fs.clone()), ys_cap.clone())
                        },
                    )
                }) as Rc<dyn Fn(List<(Vis, (u64, Ty))>) -> (Fields, List<Lexeme>)>,
                &ty_map_options(
                    ({
                        let x2fa_cap = x2fa.clone();
                        Rc::new(move |a: List<Lexeme>| -> Option<(Vis, (u64, Ty))> {
                            named_field(x1fa.clone(), x2fa_cap.clone(), a.clone())
                        })
                    }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Vis, (u64, Ty))>>,
                    ty_csv(x4a.clone()),
                ),
            )
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_variant(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<(u64, Fields)> {
    bind(
        take_name(tab.clone(), ts.clone()),
        ({
            let tab_cap = tab.clone();
            Rc::new(move |a: (u64, List<Lexeme>)| -> Option<(u64, Fields)> {
                {
                    let (n, rest) = a.clone();
                    crate::runtime::Option::map_option_borrowed(
                        ({ Rc::new(move |aa: Fields| -> (u64, Fields) { (n, aa.clone()) }) })
                            as Rc<dyn Fn(Fields) -> (u64, Fields)>,
                        &whole(
                            ({
                                let tab_capa = tab_cap.clone();
                                let fuel_capa = fuel.clone();
                                Rc::new(move |aa: List<Lexeme>| -> Option<(Fields, List<Lexeme>)> {
                                    read_fields(fuel_capa.clone(), tab_capa.clone(), aa.clone())
                                })
                            })
                                as Rc<dyn Fn(List<Lexeme>) -> Option<(Fields, List<Lexeme>)>>,
                            rest.clone(),
                        ),
                    )
                }
            })
        }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(u64, Fields)>>,
    )
}

pub fn read_fn_decl(
    fuel: BigInt,
    tab: Symtab,
    attrs: List<Attr>,
    v: Vis,
    ts: List<Lexeme>,
) -> Option<(FnDecl, List<Lexeme>)> {
    bind(
        read_fn_sig(fuel, tab.clone(), ts.clone()),
        ({
            let tab_cap = tab.clone();
            let v_cap = v;
            let attrs_cap = attrs.clone();
            Rc::new(
                move |a: (FnSig, List<Lexeme>)| -> Option<(FnDecl, List<Lexeme>)> {
                    {
                        let (siga, tail) = a.clone();
                        crate::runtime::Option::bind_borrowed(
                            &take_block(tail.clone()),
                            ({
                                let tab_capa = tab_cap.clone();
                                let sig_cap = siga.clone();
                                let v_capa = v_cap.clone();
                                let attrs_capa = attrs_cap.clone();
                                Rc::new(move |aa: (List<Lexeme>, List<Lexeme>)| -> Option<(FnDecl,
                        List<Lexeme>)> {
                        {
                          let (body, rest) = aa.clone();
                          crate::runtime::Option::map_option_borrowed(({
                                let rest_cap = rest.clone();
                                let sig_capa = sig_cap.clone();
                                let v_capb = v_capa.clone();
                                let attrs_capb = attrs_capa.clone();
                                Rc::new(move |b: Blk| -> (FnDecl, List<Lexeme>) {
                                    (FnDecl::FnDecl(attrs_capb.clone(), v_capb.clone(), sig_capa.clone(),
                                        Box::new(b.clone())), rest_cap.clone())
                                  })
                              }) as Rc<dyn Fn(Blk) -> (FnDecl, List<Lexeme>)>, &read_rust_block(expression_fuel(body.clone()),
                              tab_capa.clone(), body.clone()))
                        }
                      })
                            })
                                as Rc<
                                    dyn Fn(
                                        (List<Lexeme>, List<Lexeme>),
                                    )
                                        -> Option<(FnDecl, List<Lexeme>)>,
                                >,
                        )
                    }
                },
            )
        }) as Rc<dyn Fn((FnSig, List<Lexeme>)) -> Option<(FnDecl, List<Lexeme>)>>,
    )
}

pub fn struct_tail(
    fuel: BigInt,
    tab: Symtab,
    ts: List<Lexeme>,
) -> Option<((List<Wpred>, Fields), List<Lexeme>)> {
    match (crate::Bytes::uncons(ts.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => bind(
            read_where(fuel.clone(), tab.clone(), ts.clone()),
            ({
                let tab_cap = tab.clone();
                Rc::new(move |a: (List<Wpred>, List<Lexeme>)| -> Option<((List<Wpred>,
                Fields), List<Lexeme>)> {
              {
                let (ws, after) = a.clone();
                match (crate::Bytes::uncons(after.clone())) {
                  Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Atom(_, _), _)) => crate::runtime::Option::map_option_borrowed(
                    ({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Group(Delim::Round,
                        _), _)) => crate::runtime::Option::map_option_borrowed(({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Group(Delim::Square,
                        _), _)) => crate::runtime::Option::map_option_borrowed(({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Group(Delim::Curly,
                        p0), ys)) => {
                    let body = *p0;
                    crate::runtime::Option::map_option_borrowed(({
                          let ys_cap = ys.clone();
                          let ws_cap = ws.clone();
                          Rc::new(move |fs: List<(Vis, (u64, Ty))>| -> ((List<Wpred>,
                                Fields), List<Lexeme>) {
                              ((ws_cap.clone(), Fields::FNamed(fs.clone())), ys_cap.clone())
                            })
                        }) as Rc<dyn Fn(List<(Vis, (u64, Ty))>) -> ((List<Wpred>,
                          Fields), List<Lexeme>)>, &ty_map_options(({
                            let tab_capa = tab_cap.clone();
                            let fuel_capa = fuel.clone();
                            Rc::new(move |aa: List<Lexeme>| -> Option<(Vis, (u64,
                                  Ty))> {
                                named_field(fuel_capa.clone(), tab_capa.clone(), aa.clone())
                              })
                          }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Vis, (u64, Ty))>>,
                        ty_csv(body.clone())))
                  }, _ => panic!("non-exhaustive match")
                }
              }
            })
            })
                as Rc<
                    dyn Fn(
                        (List<Wpred>, List<Lexeme>),
                    ) -> Option<((List<Wpred>, Fields), List<Lexeme>)>,
                >,
        ),
        Option::Some((Lexeme::Atom(_, _), _)) => bind(
            read_where(fuel.clone(), tab.clone(), ts.clone()),
            ({
                let tab_cap = tab.clone();
                Rc::new(move |a: (List<Wpred>, List<Lexeme>)| -> Option<((List<Wpred>,
                Fields), List<Lexeme>)> {
              {
                let (ws, after) = a.clone();
                match (crate::Bytes::uncons(after.clone())) {
                  Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Atom(_, _), _)) => crate::runtime::Option::map_option_borrowed(
                    ({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Group(Delim::Round,
                        _), _)) => crate::runtime::Option::map_option_borrowed(({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Group(Delim::Square,
                        _), _)) => crate::runtime::Option::map_option_borrowed(({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Group(Delim::Curly,
                        p0), ys)) => {
                    let body = *p0;
                    crate::runtime::Option::map_option_borrowed(({
                          let ys_cap = ys.clone();
                          let ws_cap = ws.clone();
                          Rc::new(move |fs: List<(Vis, (u64, Ty))>| -> ((List<Wpred>,
                                Fields), List<Lexeme>) {
                              ((ws_cap.clone(), Fields::FNamed(fs.clone())), ys_cap.clone())
                            })
                        }) as Rc<dyn Fn(List<(Vis, (u64, Ty))>) -> ((List<Wpred>,
                          Fields), List<Lexeme>)>, &ty_map_options(({
                            let tab_capa = tab_cap.clone();
                            let fuel_capa = fuel.clone();
                            Rc::new(move |aa: List<Lexeme>| -> Option<(Vis, (u64,
                                  Ty))> {
                                named_field(fuel_capa.clone(), tab_capa.clone(), aa.clone())
                              })
                          }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Vis, (u64, Ty))>>,
                        ty_csv(body.clone())))
                  }, _ => panic!("non-exhaustive match")
                }
              }
            })
            })
                as Rc<
                    dyn Fn(
                        (List<Wpred>, List<Lexeme>),
                    ) -> Option<((List<Wpred>, Fields), List<Lexeme>)>,
                >,
        ),
        Option::Some((Lexeme::Group(Delim::Round, p0), ys)) => {
            let args = *p0;
            bind(
                ty_map_options(
                    ({
                        let tab_cap = tab.clone();
                        let fuel_cap = fuel.clone();
                        Rc::new(move |a: List<Lexeme>| -> Option<(Vis, Ty)> {
                            tuple_field(fuel_cap.clone(), tab_cap.clone(), a.clone())
                        })
                    }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Vis, Ty)>>,
                    ty_csv(args.clone()),
                ),
                ({
                    let ys_cap = ys.clone();
                    let tab_cap = tab.clone();
                    Rc::new(move |fields: List<(Vis, Ty)>| -> Option<((List<Wpred>,
                  Fields), List<Lexeme>)> {
                crate::runtime::Option::bind_borrowed(&read_where(fuel.clone(),
                    tab_cap.clone(), ys_cap.clone()), ({
                      let fields_cap = fields.clone();
                      Rc::new(move |a: (List<Wpred>, List<Lexeme>)| -> Option<((List<Wpred>,
                            Fields), List<Lexeme>)> {
                          {
                            let (ws, after) = a.clone();
                            crate::runtime::Option::map_option_borrowed(({
                                  let fields_capa = fields_cap.clone();
                                  let ws_cap = ws.clone();
                                  Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                                      List<Lexeme>) {
                                      ((ws_cap.clone(), Fields::FTuple(fields_capa.clone())),
                                        aa.clone())
                                    })
                                }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                                List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                                after.clone()))
                          }
                        })
                    }) as Rc<dyn Fn((List<Wpred>, List<Lexeme>)) -> Option<((List<Wpred>,
                      Fields), List<Lexeme>)>>)
              })
                })
                    as Rc<dyn Fn(List<(Vis, Ty)>) -> Option<((List<Wpred>, Fields), List<Lexeme>)>>,
            )
        }
        Option::Some((Lexeme::Group(Delim::Square, _), _)) => bind(
            read_where(fuel.clone(), tab.clone(), ts.clone()),
            ({
                let tab_cap = tab.clone();
                Rc::new(move |a: (List<Wpred>, List<Lexeme>)| -> Option<((List<Wpred>,
                Fields), List<Lexeme>)> {
              {
                let (ws, after) = a.clone();
                match (crate::Bytes::uncons(after.clone())) {
                  Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Atom(_, _), _)) => crate::runtime::Option::map_option_borrowed(
                    ({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Group(Delim::Round,
                        _), _)) => crate::runtime::Option::map_option_borrowed(({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Group(Delim::Square,
                        _), _)) => crate::runtime::Option::map_option_borrowed(({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Group(Delim::Curly,
                        p0), ys)) => {
                    let body = *p0;
                    crate::runtime::Option::map_option_borrowed(({
                          let ys_cap = ys.clone();
                          let ws_cap = ws.clone();
                          Rc::new(move |fs: List<(Vis, (u64, Ty))>| -> ((List<Wpred>,
                                Fields), List<Lexeme>) {
                              ((ws_cap.clone(), Fields::FNamed(fs.clone())), ys_cap.clone())
                            })
                        }) as Rc<dyn Fn(List<(Vis, (u64, Ty))>) -> ((List<Wpred>,
                          Fields), List<Lexeme>)>, &ty_map_options(({
                            let tab_capa = tab_cap.clone();
                            let fuel_capa = fuel.clone();
                            Rc::new(move |aa: List<Lexeme>| -> Option<(Vis, (u64,
                                  Ty))> {
                                named_field(fuel_capa.clone(), tab_capa.clone(), aa.clone())
                              })
                          }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Vis, (u64, Ty))>>,
                        ty_csv(body.clone())))
                  }, _ => panic!("non-exhaustive match")
                }
              }
            })
            })
                as Rc<
                    dyn Fn(
                        (List<Wpred>, List<Lexeme>),
                    ) -> Option<((List<Wpred>, Fields), List<Lexeme>)>,
                >,
        ),
        Option::Some((Lexeme::Group(Delim::Curly, _), _)) => bind(
            read_where(fuel.clone(), tab.clone(), ts.clone()),
            ({
                let tab_cap = tab.clone();
                Rc::new(move |a: (List<Wpred>, List<Lexeme>)| -> Option<((List<Wpred>,
                Fields), List<Lexeme>)> {
              {
                let (ws, after) = a.clone();
                match (crate::Bytes::uncons(after.clone())) {
                  Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Atom(_, _), _)) => crate::runtime::Option::map_option_borrowed(
                    ({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Group(Delim::Round,
                        _), _)) => crate::runtime::Option::map_option_borrowed(({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Group(Delim::Square,
                        _), _)) => crate::runtime::Option::map_option_borrowed(({
                        let ws_cap = ws.clone();
                        Rc::new(move |aa: List<Lexeme>| -> ((List<Wpred>, Fields),
                            List<Lexeme>) {
                            ((ws_cap.clone(), Fields::FUnit), aa.clone())
                          })
                      }) as Rc<dyn Fn(List<Lexeme>) -> ((List<Wpred>, Fields),
                      List<Lexeme>)>, &after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                      after.clone())), Option::Some((Lexeme::Group(Delim::Curly,
                        p0), ys)) => {
                    let body = *p0;
                    crate::runtime::Option::map_option_borrowed(({
                          let ys_cap = ys.clone();
                          let ws_cap = ws.clone();
                          Rc::new(move |fs: List<(Vis, (u64, Ty))>| -> ((List<Wpred>,
                                Fields), List<Lexeme>) {
                              ((ws_cap.clone(), Fields::FNamed(fs.clone())), ys_cap.clone())
                            })
                        }) as Rc<dyn Fn(List<(Vis, (u64, Ty))>) -> ((List<Wpred>,
                          Fields), List<Lexeme>)>, &ty_map_options(({
                            let tab_capa = tab_cap.clone();
                            let fuel_capa = fuel.clone();
                            Rc::new(move |aa: List<Lexeme>| -> Option<(Vis, (u64,
                                  Ty))> {
                                named_field(fuel_capa.clone(), tab_capa.clone(), aa.clone())
                              })
                          }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Vis, (u64, Ty))>>,
                        ty_csv(body.clone())))
                  }, _ => panic!("non-exhaustive match")
                }
              }
            })
            })
                as Rc<
                    dyn Fn(
                        (List<Wpred>, List<Lexeme>),
                    ) -> Option<((List<Wpred>, Fields), List<Lexeme>)>,
                >,
        ),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_attrs(x1ja: BigInt, xa: List<Lexeme>) -> Option<(List<Attr>, List<Lexeme>)> {
    if (x1ja.clone() == BigInt::ZERO) {
        Option::<(List<Attr>, List<Lexeme>)>::None
    } else {
        match (crate::Bytes::uncons(xa.clone())) {
            Option::<(Lexeme, List<Lexeme>)>::None => Option::Some((
                identity::<List<Attr>>(List::nil()),
                identity::<List<Lexeme>>(List::nil()),
            )),
            Option::Some((Lexeme::Atom(LexKind::NameTok, x4a), ys)) => Option::Some((
                identity::<List<Attr>>(List::nil()),
                identity::<List<Lexeme>>(List::cons(
                    Lexeme::Atom(LexKind::NameTok, x4a.clone()),
                    ys.clone(),
                )),
            )),
            Option::Some((Lexeme::Atom(LexKind::LiteralTok, x4a), ys)) => Option::Some((
                identity::<List<Attr>>(List::nil()),
                identity::<List<Lexeme>>(List::cons(
                    Lexeme::Atom(LexKind::LiteralTok, x4a.clone()),
                    ys.clone(),
                )),
            )),
            Option::Some((Lexeme::Atom(LexKind::PunctTok, x4a), ys)) => {
                match (crate::Bytes::uncons(ys.clone())) {
                    Option::<(Lexeme, List<Lexeme>)>::None => Option::Some((
                        identity::<List<Attr>>(List::nil()),
                        identity::<List<Lexeme>>(List::cons(
                            Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                            identity::<List<Lexeme>>(List::nil()),
                        )),
                    )),
                    Option::Some((Lexeme::Atom(x4ca, x3fa), ysa)) => Option::Some((
                        identity::<List<Attr>>(List::nil()),
                        identity::<List<Lexeme>>(List::cons(
                            Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                            identity::<List<Lexeme>>(List::cons(
                                Lexeme::Atom(x4ca, x3fa.clone()),
                                ysa.clone(),
                            )),
                        )),
                    )),
                    Option::Some((Lexeme::Group(Delim::Round, p0), ysa)) => {
                        let x3a = *p0;
                        Option::Some((
                            identity::<List<Attr>>(List::nil()),
                            identity::<List<Lexeme>>(List::cons(
                                Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                                identity::<List<Lexeme>>(List::cons(
                                    Lexeme::Group(Delim::Round, Box::new(x3a.clone())),
                                    ysa.clone(),
                                )),
                            )),
                        ))
                    }
                    Option::Some((Lexeme::Group(Delim::Square, p0), ysa)) => {
                        let x3a = *p0;
                        if (crate::Bytes::text_equal(
                            x4a.clone(),
                            identity::<List<u8>>(List::literal(b"#")),
                        )) {
                            crate::runtime::Option::bind_borrowed(
                                &read_attr(x3a.clone()),
                                ({
                                    let ys_cap = ysa.clone();
                                    Rc::new(move |a: Attr| -> Option<(List<Attr>, List<Lexeme>)> {
                                        crate::runtime::Option::bind_borrowed(
                                            &read_attrs(
                                                match ((
                                                    x1ja.clone(),
                                                    <BigInt as One>::one().clone(),
                                                )) {
                                                    (m, n) => {
                                                        if (m <= n) {
                                                            BigInt::ZERO
                                                        } else {
                                                            m - n
                                                        }
                                                    }
                                                },
                                                ys_cap.clone(),
                                            ),
                                            ({
                                                let a_cap = a.clone();
                                                Rc::new(move |b: (List<Attr>, List<Lexeme>)| -> Option<(List<Attr>,
                                List<Lexeme>)> {
                                {
                                  let (asa, rest) = b.clone();
                                  Option::Some((identity::<List<Attr>>(List::cons(a_cap.clone(),
                                          asa.clone())), rest.clone()))
                                }
                              })
                                            })
                                                as Rc<
                                                    dyn Fn(
                                                        (List<Attr>, List<Lexeme>),
                                                    )
                                                        -> Option<(List<Attr>, List<Lexeme>)>,
                                                >,
                                        )
                                    })
                                })
                                    as Rc<dyn Fn(Attr) -> Option<(List<Attr>, List<Lexeme>)>>,
                            )
                        } else {
                            Option::Some((
                                identity::<List<Attr>>(List::nil()),
                                identity::<List<Lexeme>>(List::cons(
                                    Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                                    identity::<List<Lexeme>>(List::cons(
                                        Lexeme::Group(Delim::Square, Box::new(x3a.clone())),
                                        ysa.clone(),
                                    )),
                                )),
                            ))
                        }
                    }
                    Option::Some((Lexeme::Group(Delim::Curly, p0), ysa)) => {
                        let x3a = *p0;
                        Option::Some((
                            identity::<List<Attr>>(List::nil()),
                            identity::<List<Lexeme>>(List::cons(
                                Lexeme::Atom(LexKind::PunctTok, x4a.clone()),
                                identity::<List<Lexeme>>(List::cons(
                                    Lexeme::Group(Delim::Curly, Box::new(x3a.clone())),
                                    ysa.clone(),
                                )),
                            )),
                        ))
                    }
                    _ => panic!("non-exhaustive match"),
                }
            }
            Option::Some((Lexeme::Atom(LexKind::CommentTok, x4a), ys)) => Option::Some((
                identity::<List<Attr>>(List::nil()),
                identity::<List<Lexeme>>(List::cons(
                    Lexeme::Atom(LexKind::CommentTok, x4a.clone()),
                    ys.clone(),
                )),
            )),
            Option::Some((Lexeme::Group(x4ba, p0), ys)) => {
                let x3ea = *p0;
                Option::Some((
                    identity::<List<Attr>>(List::nil()),
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Group(x4ba, Box::new(x3ea.clone())),
                        ys.clone(),
                    )),
                ))
            }
            _ => panic!("non-exhaustive match"),
        }
    }
}

pub fn read_method(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<(FnDecl, List<Lexeme>)> {
    bind(
        read_attrs(fuel.clone(), ts.clone()),
        ({
            let tab_cap = tab.clone();
            Rc::new(
                move |a: (List<Attr>, List<Lexeme>)| -> Option<(FnDecl, List<Lexeme>)> {
                    {
                        let (attrs, rest) = a.clone();
                        crate::runtime::Option::bind_borrowed(
                            &read_vis(rest.clone()),
                            ({
                                let attrs_cap = attrs.clone();
                                let tab_capa = tab_cap.clone();
                                let fuel_capa = fuel.clone();
                                Rc::new(move |aa: (Vis, List<Lexeme>)| -> Option<(FnDecl,
                        List<Lexeme>)> {
                        {
                          let (v, tail) = aa.clone();
                          crate::runtime::Option::bind_borrowed(&after_token(token_name(identity::<List<u8>>(List::literal(
                                    b"fn"))), tail.clone()), ({
                                let v_cap = v.clone();
                                let attrs_capa = attrs_cap.clone();
                                let tab_capb = tab_capa.clone();
                                let fuel_capb = fuel_capa.clone();
                                Rc::new(move |ab: List<Lexeme>| -> Option<(FnDecl, List<Lexeme>)> {
                                    read_fn_decl(fuel_capb.clone(), tab_capb.clone(), attrs_capa.clone(),
                                      v_cap.clone(), ab.clone())
                                  })
                              }) as Rc<dyn Fn(List<Lexeme>) -> Option<(FnDecl, List<Lexeme>)>>)
                        }
                      })
                            })
                                as Rc<
                                    dyn Fn((Vis, List<Lexeme>)) -> Option<(FnDecl, List<Lexeme>)>,
                                >,
                        )
                    }
                },
            )
        }) as Rc<dyn Fn((List<Attr>, List<Lexeme>)) -> Option<(FnDecl, List<Lexeme>)>>,
    )
}

pub fn read_item(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<(Item, List<Lexeme>)> {
    if (fuel.clone() == BigInt::ZERO) {
        Option::<(Item, List<Lexeme>)>::None
    } else {
        bind(
            read_attrs(
                suc(match ((fuel.clone(), <BigInt as One>::one().clone())) {
                    (m, n) => {
                        if (m <= n) {
                            BigInt::ZERO
                        } else {
                            m - n
                        }
                    }
                }),
                ts.clone(),
            ),
            ({
                let tab_cap = tab.clone();
                Rc::new(
                    move |a: (List<Attr>, List<Lexeme>)| -> Option<(Item, List<Lexeme>)> {
                        {
                            let (attrs, rest) = a.clone();
                            crate::runtime::Option::bind_borrowed(
                                &read_vis(rest.clone()),
                                ({
                                    let attrs_cap = attrs.clone();
                                    let tab_capa = tab_cap.clone();
                                    let fuel_capa = fuel.clone();
                                    Rc::new(move |aa: (Vis, List<Lexeme>)| -> Option<(Item,
                          List<Lexeme>)> {
                          {
                            let (v, xs) = aa.clone();
                            match (crate::Bytes::uncons(xs.clone())) {
                              Option::<(Lexeme, List<Lexeme>)>::None => Option::<(Item,
                                List<Lexeme>)>::None, Option::Some((Lexeme::Atom(LexKind::NameTok,
                                    tag), ys)) => {
                                let ty = ({
                                    let tab_capb = tab_capa.clone();
                                    let fuel_capb = fuel_capa.clone();
                                    Rc::new(move |ab: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                        read_type(match ((fuel_capb.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                          }, tab_capb.clone(), ab.clone())
                                      })
                                  }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>>;
                                let name = ({
                                    let tab_capb = tab_capa.clone();
                                    Rc::new(move |ab: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                        take_name(tab_capb.clone(), ab.clone())
                                      })
                                  }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>;
                                let generic = ({
                                    let tab_capb = tab_capa.clone();
                                    let fuel_capb = fuel_capa.clone();
                                    Rc::new(move |ab: List<Lexeme>| -> Option<(List<Gparam>,
                                        List<Lexeme>)> {
                                        read_generics(match ((fuel_capb.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                          }, tab_capb.clone(), ab.clone())
                                      })
                                  }) as Rc<dyn Fn(List<Lexeme>) -> Option<(List<Gparam>,
                                  List<Lexeme>)>>;
                                let predicates = ({
                                    let tab_capb = tab_capa.clone();
                                    let fuel_capb = fuel_capa.clone();
                                    Rc::new(move |ab: List<Lexeme>| -> Option<(List<Wpred>,
                                        List<Lexeme>)> {
                                        read_where(match ((fuel_capb.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                          }, tab_capb.clone(), ab.clone())
                                      })
                                  }) as Rc<dyn Fn(List<Lexeme>) -> Option<(List<Wpred>,
                                  List<Lexeme>)>>;
                                let semicolon = Rc::new(move |ab: List<Lexeme>| -> Option<List<Lexeme>> {
                                    after_token(ty_sym(identity::<List<u8>>(List::literal(b";"))),
                                      ab.clone())
                                  }) as Rc<dyn Fn(List<Lexeme>) -> Option<List<Lexeme>>>;
                                if (crate::Bytes::text_equal(tag.clone(), identity::<List<u8>>(List::literal(b"fn")))) {
                                  crate::runtime::Option::map_option_borrowed(Rc::new(move |ab: (FnDecl,
                                        List<Lexeme>)| -> (Item, List<Lexeme>) {
                                        apfst(Rc::new(move |ac: FnDecl| -> Item {
                                            Item::IFn(ac.clone())
                                            }) as Rc<dyn Fn(FnDecl) -> Item>, ab.clone())
                                      }) as Rc<dyn Fn((FnDecl, List<Lexeme>)) -> (Item, List<Lexeme>)>,
                                    &read_fn_decl(match ((fuel_capa.clone(), <BigInt as One>::one().clone())) {
                                        (m, n) => if (m <= n) {
                                          BigInt::ZERO
                                        } else {
                                          m - n
                                        }
                                      }, tab_capa.clone(), attrs_cap.clone(), v.clone(), ys.clone()))
                                } else {
                                  if (crate::Bytes::text_equal(tag.clone(), identity::<List<u8>>(List::literal(b"struct")))) {
                                    crate::runtime::Option::bind_borrowed(&(*name)(ys.clone()),
                                      ({
                                          let v_cap = v.clone();
                                          let attrs_capa = attrs_cap.clone();
                                          let tab_capb = tab_capa.clone();
                                          let fuel_capb = fuel_capa.clone();
                                          let generic_cap = generic.clone();
                                          Rc::new(move |ab: (u64, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (n, r) = ab.clone();
                                            crate::runtime::Option::bind_borrowed(&(*generic_cap)(r.clone()),
                                            ({
                                            let n_cap = n;
                                            let v_capa = v_cap.clone();
                                            let attrs_capb = attrs_capa.clone();
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            Rc::new(move |ac: (List<Gparam>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (gs, ra) = ac.clone();
                                            crate::runtime::Option::bind_borrowed(&struct_tail(match ((fuel_capc.clone(),
                                            <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capc.clone(), ra.clone()), ({
                                            let gs_cap = gs.clone();
                                            let n_capa = n_cap;
                                            let v_capb = v_capa.clone();
                                            let attrs_capc = attrs_capb.clone();
                                            Rc::new(move |ad: ((List<Wpred>, Fields), List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (ae, b) = ad.clone();
                                            (*({
                                            let (ws, fs) = ae.clone();
                                            ({
                                            let fs_cap = fs.clone();
                                            let ws_cap = ws.clone();
                                            let gs_capa = gs_cap.clone();
                                            let n_capb = n_capa;
                                            let v_capc = v_capb.clone();
                                            let attrs_capd = attrs_capc.clone();
                                            Rc::new(move |more: List<Lexeme>| -> Option<(Item, List<Lexeme>)> {
                                            Option::Some((Item::IStruct(attrs_capd.clone(), v_capc.clone(),
                                            n_capb, gs_capa.clone(), ws_cap.clone(), fs_cap.clone()),
                                            more.clone()))
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Item, List<Lexeme>)>>
                                            }))(b.clone())
                                            }
                                            })
                                            }) as Rc<dyn Fn(((List<Wpred>, Fields), List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Gparam>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                        }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(Item,
                                        List<Lexeme>)>>)
                                  } else {
                                    if (crate::Bytes::text_equal(tag.clone(), identity::<List<u8>>(List::literal(b"enum")))) {
                                      crate::runtime::Option::bind_borrowed(&(*name)(ys.clone()),
                                        ({
                                            let v_cap = v.clone();
                                            let attrs_capa = attrs_cap.clone();
                                            let tab_capb = tab_capa.clone();
                                            let fuel_capb = fuel_capa.clone();
                                            let predicates_cap = predicates.clone();
                                            let generic_cap = generic.clone();
                                            Rc::new(move |ab: (u64, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (n, r) = ab.clone();
                                            crate::runtime::Option::bind_borrowed(&(*generic_cap)(r.clone()),
                                            ({
                                            let n_cap = n;
                                            let v_capa = v_cap.clone();
                                            let attrs_capb = attrs_capa.clone();
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            let predicates_capa = predicates_cap.clone();
                                            Rc::new(move |ac: (List<Gparam>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (gs, ra) = ac.clone();
                                            crate::runtime::Option::bind_borrowed(&(*predicates_capa)(ra.clone()),
                                            ({
                                            let gs_cap = gs.clone();
                                            let n_capa = n_cap;
                                            let v_capb = v_capa.clone();
                                            let attrs_capc = attrs_capb.clone();
                                            let tab_capd = tab_capc.clone();
                                            let fuel_capd = fuel_capc.clone();
                                            Rc::new(move |ad: (List<Wpred>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (ws, rb) = ad.clone();
                                            crate::runtime::Option::bind_borrowed(&take_block(rb.clone()),
                                            ({
                                            let ws_cap = ws.clone();
                                            let gs_capa = gs_cap.clone();
                                            let n_capb = n_capa;
                                            let v_capc = v_capb.clone();
                                            let attrs_capd = attrs_capc.clone();
                                            let tab_cape = tab_capd.clone();
                                            let fuel_cape = fuel_capd.clone();
                                            Rc::new(move |ae: (List<Lexeme>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (body, more) = ae.clone();
                                            crate::runtime::Option::bind_borrowed(&ty_map_options(({
                                            let tab_capf = tab_cape.clone();
                                            let fuel_capf = fuel_cape.clone();
                                            Rc::new(move |af: List<Lexeme>| -> Option<(u64, Fields)> {
                                            read_variant(match ((fuel_capf.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capf.clone(), af.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, Fields)>>,
                                            ty_csv(body.clone())), ({
                                            let more_cap = more.clone();
                                            let ws_capa = ws_cap.clone();
                                            let gs_capb = gs_capa.clone();
                                            let n_capc = n_capb;
                                            let v_capd = v_capc.clone();
                                            let attrs_cape = attrs_capd.clone();
                                            Rc::new(move |variants: List<(u64, Fields)>| -> Option<(Item,
                                            List<Lexeme>)> {
                                            Option::Some((Item::IEnum(attrs_cape.clone(), v_capd.clone(),
                                            n_capc, gs_capb.clone(), ws_capa.clone(), variants.clone()),
                                            more_cap.clone()))
                                            })
                                            }) as Rc<dyn Fn(List<(u64, Fields)>) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Wpred>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Gparam>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                          }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(Item,
                                          List<Lexeme>)>>)
                                    } else {
                                      if (crate::Bytes::text_equal(tag.clone(), identity::<List<u8>>(List::literal(b"use"))) && list_all(
                                          Rc::new(move |ab: Attr| -> bool {
                                            crate::parser::is_allow_borrowed(&ab.clone())
                                            }) as Rc<dyn Fn(Attr) -> bool>, attrs_cap.clone())) {
                                        crate::runtime::Option::bind_borrowed(&read_use_tree(match ((fuel_capa.clone(),
                                            <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capa.clone(), ys.clone()), ({
                                            let semicolon_cap = semicolon.clone();
                                            let v_cap = v.clone();
                                            let attrs_capa = attrs_cap.clone();
                                            Rc::new(move |ab: (UseTree, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (tree, r) = ab.clone();
                                            crate::runtime::Option::map_option_borrowed(({
                                            let tree_cap = tree.clone();
                                            let v_capa = v_cap.clone();
                                            let attrs_capb = attrs_capa.clone();
                                            Rc::new(move |ac: List<Lexeme>| -> (Item, List<Lexeme>) {
                                            (attributed_item(attrs_capb.clone(), Item::IUse(v_capa.clone(),
                                            tree_cap.clone())), ac.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> (Item, List<Lexeme>)>,
                                            &(*semicolon_cap)(r.clone()))
                                            }
                                            })
                                            }) as Rc<dyn Fn((UseTree, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                      } else {
                                        if (crate::Bytes::text_equal(tag.clone(), identity::<List<u8>>(List::literal(b"mod"))) && list_all(
                                            Rc::new(move |ab: Attr| -> bool {
                                            crate::parser::is_allow_borrowed(&ab.clone())
                                            }) as Rc<dyn Fn(Attr) -> bool>, attrs_cap.clone())) {
                                          crate::runtime::Option::bind_borrowed(&(*name)(ys.clone()),
                                            ({
                                            let tab_capb = tab_capa.clone();
                                            let fuel_capb = fuel_capa.clone();
                                            let semicolon_cap = semicolon.clone();
                                            let v_cap = v.clone();
                                            let attrs_capa = attrs_cap.clone();
                                            Rc::new(move |ab: (u64, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (n, r) = ab.clone();
                                            match (crate::Bytes::uncons(r.clone())) {
                                            Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                                            let n_cap = n;
                                            let v_capa = v_cap.clone();
                                            let attrs_capb = attrs_capa.clone();
                                            Rc::new(move |ac: List<Lexeme>| -> (Item, List<Lexeme>) {
                                            (attributed_item(attrs_capb.clone(), Item::IMod(v_capa.clone(),
                                            n_cap, Box::new(Option::<List<Item>>::None))), ac.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> (Item, List<Lexeme>)>,
                                            &(*semicolon_cap)(r.clone())), Option::Some((Lexeme::Atom(_,
                                            _), _)) => crate::runtime::Option::map_option_borrowed(({
                                            let n_cap = n;
                                            let v_capa = v_cap.clone();
                                            let attrs_capb = attrs_capa.clone();
                                            Rc::new(move |ac: List<Lexeme>| -> (Item, List<Lexeme>) {
                                            (attributed_item(attrs_capb.clone(), Item::IMod(v_capa.clone(),
                                            n_cap, Box::new(Option::<List<Item>>::None))), ac.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> (Item, List<Lexeme>)>,
                                            &(*semicolon_cap)(r.clone())), Option::Some((Lexeme::Group(Delim::Round,
                                            _), _)) => crate::runtime::Option::map_option_borrowed(({
                                            let n_cap = n;
                                            let v_capa = v_cap.clone();
                                            let attrs_capb = attrs_capa.clone();
                                            Rc::new(move |ac: List<Lexeme>| -> (Item, List<Lexeme>) {
                                            (attributed_item(attrs_capb.clone(), Item::IMod(v_capa.clone(),
                                            n_cap, Box::new(Option::<List<Item>>::None))), ac.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> (Item, List<Lexeme>)>,
                                            &(*semicolon_cap)(r.clone())), Option::Some((Lexeme::Group(Delim::Square,
                                            _), _)) => crate::runtime::Option::map_option_borrowed(({
                                            let n_cap = n;
                                            let v_capa = v_cap.clone();
                                            let attrs_capb = attrs_capa.clone();
                                            Rc::new(move |ac: List<Lexeme>| -> (Item, List<Lexeme>) {
                                            (attributed_item(attrs_capb.clone(), Item::IMod(v_capa.clone(),
                                            n_cap, Box::new(Option::<List<Item>>::None))), ac.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> (Item, List<Lexeme>)>,
                                            &(*semicolon_cap)(r.clone())), Option::Some((Lexeme::Group(Delim::Curly,
                                            p0), ysa)) => {
                                            let body = *p0;
                                            crate::runtime::Option::map_option_borrowed(({
                                            let ys_cap = ysa.clone();
                                            let n_cap = n;
                                            let v_capa = v_cap.clone();
                                            let attrs_capb = attrs_capa.clone();
                                            Rc::new(move |xsa: List<Item>| -> (Item, List<Lexeme>) {
                                            (attributed_item(attrs_capb.clone(), Item::IMod(v_capa.clone(),
                                            n_cap, Box::new(Option::Some(xsa.clone())))), ys_cap.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Item>) -> (Item, List<Lexeme>)>,
                                            &read_module_items(match ((fuel_capb.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, ({
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            Rc::new(move |ac: List<Lexeme>| -> Option<(Item, List<Lexeme>)> {
                                            read_item(match ((fuel_capc.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capc.clone(), ac.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Item, List<Lexeme>)>>,
                                            body.clone()))
                                            }, _ => panic!("non-exhaustive match")
                                            }
                                            }
                                            })
                                            }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                        } else {
                                          if (crate::Bytes::text_equal(tag.clone(), identity::<List<u8>>(List::literal(b"impl"))) && crate::util::equal_vis_borrowed(
                                            &v, &Vis::Priv)) {
                                            crate::runtime::Option::bind_borrowed(&(*generic)(ys.clone()),
                                            ({
                                            let attrs_capa = attrs_cap.clone();
                                            let predicates_cap = predicates.clone();
                                            let tab_capb = tab_capa.clone();
                                            let fuel_capb = fuel_capa.clone();
                                            Rc::new(move |ab: (List<Gparam>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (gs, r) = ab.clone();
                                            bind(read_impl_head(match ((fuel_capb.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capb.clone(), r.clone()), ({
                                            let gs_cap = gs.clone();
                                            let attrs_capb = attrs_capa.clone();
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            let predicates_capa = predicates_cap.clone();
                                            Rc::new(move |ac: ((Option<List<u64>>, Ty), List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (ad, b) = ac.clone();
                                            (*({
                                            let (tr, t) = ad.clone();
                                            ({
                                            let t_cap = t.clone();
                                            let tr_cap = tr.clone();
                                            let gs_capa = gs_cap.clone();
                                            let attrs_capc = attrs_capb.clone();
                                            let tab_capd = tab_capc.clone();
                                            let fuel_capd = fuel_capc.clone();
                                            let predicates_capb = predicates_capa.clone();
                                            Rc::new(move |ra: List<Lexeme>| -> Option<(Item, List<Lexeme>)> {
                                            crate::runtime::Option::bind_borrowed(&(*predicates_capb)(ra.clone()),
                                            ({
                                            let t_capa = t_cap.clone();
                                            let tr_capa = tr_cap.clone();
                                            let gs_capb = gs_capa.clone();
                                            let attrs_capd = attrs_capc.clone();
                                            let tab_cape = tab_capd.clone();
                                            let fuel_cape = fuel_capd.clone();
                                            Rc::new(move |ae: (List<Wpred>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (ws, rb) = ae.clone();
                                            crate::runtime::Option::bind_borrowed(&take_block(rb.clone()),
                                            ({
                                            let ws_cap = ws.clone();
                                            let t_capb = t_capa.clone();
                                            let tr_capb = tr_capa.clone();
                                            let gs_capc = gs_capb.clone();
                                            let attrs_cape = attrs_capd.clone();
                                            let tab_capf = tab_cape.clone();
                                            let fuel_capf = fuel_cape.clone();
                                            Rc::new(move |af: (List<Lexeme>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (body, more) = af.clone();
                                            crate::runtime::Option::bind_borrowed(&read_many(match ((fuel_capf.clone(),
                                            <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, ({
                                            let tab_capg = tab_capf.clone();
                                            let fuel_capg = fuel_capf.clone();
                                            Rc::new(move |ag: List<Lexeme>| -> Option<(FnDecl, List<Lexeme>)> {
                                            read_method(match ((fuel_capg.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capg.clone(), ag.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(FnDecl, List<Lexeme>)>>,
                                            body.clone()), ({
                                            let more_cap = more.clone();
                                            let ws_capa = ws_cap.clone();
                                            let t_capc = t_capb.clone();
                                            let tr_capc = tr_capb.clone();
                                            let gs_capd = gs_capc.clone();
                                            let attrs_capf = attrs_cape.clone();
                                            Rc::new(move |fns: List<FnDecl>| -> Option<(Item, List<Lexeme>)> {
                                            Option::Some((Item::IImpl(attrs_capf.clone(), gs_capd.clone(),
                                            tr_capc.clone(), t_capc.clone(), ws_capa.clone(), fns.clone()),
                                            more_cap.clone()))
                                            })
                                            }) as Rc<dyn Fn(List<FnDecl>) -> Option<(Item, List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Wpred>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Item, List<Lexeme>)>>
                                            }))(b.clone())
                                            }
                                            })
                                            }) as Rc<dyn Fn(((Option<List<u64>>, Ty), List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Gparam>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                          } else {
                                            if (crate::Bytes::text_equal(tag.clone(), identity::<List<u8>>(List::literal(b"trait")))) {
                                            bind(read_path(tab_capa.clone(), ys.clone()), ({
                                            let v_cap = v.clone();
                                            let attrs_capa = attrs_cap.clone();
                                            let predicates_cap = predicates.clone();
                                            let tab_capb = tab_capa.clone();
                                            let fuel_capb = fuel_capa.clone();
                                            let generic_cap = generic.clone();
                                            Rc::new(move |ab: (List<u64>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (tr, r) = ab.clone();
                                            crate::runtime::Option::bind_borrowed(&(*generic_cap)(r.clone()),
                                            ({
                                            let tr_cap = tr.clone();
                                            let v_capa = v_cap.clone();
                                            let attrs_capb = attrs_capa.clone();
                                            let predicates_capa = predicates_cap.clone();
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            Rc::new(move |ac: (List<Gparam>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (gs, ra) = ac.clone();
                                            bind(if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            ra.clone())) {
                                            {
                                            let (bs, suffix) = split_plain(token_name(identity::<List<u8>>(List::literal(b"where"))),
                                            tl(ra.clone()));
                                            match ((take_while(Rc::new(move |ad: Lexeme| -> bool {
                                            (*comp(Rc::new(move |ae: bool| -> bool {
                                            !ae
                                            }) as Rc<dyn Fn(bool) -> bool>, Rc::new(move |ae: Lexeme| -> bool {
                                            crate::parser::header_end_borrowed(&ae.clone())
                                            }) as Rc<dyn Fn(Lexeme) -> bool>))(ad.clone())
                                            }) as Rc<dyn Fn(Lexeme) -> bool>, bs.clone()), drop_while(Rc::new(move |ad: Lexeme| -> bool {
                                            (*comp(Rc::new(move |ae: bool| -> bool {
                                            !ae
                                            }) as Rc<dyn Fn(bool) -> bool>, Rc::new(move |ae: Lexeme| -> bool {
                                            crate::parser::header_end_borrowed(&ae.clone())
                                            }) as Rc<dyn Fn(Lexeme) -> bool>))(ad.clone())
                                            }) as Rc<dyn Fn(Lexeme) -> bool>, bs.clone()))) {
                                            (bsa, suite) => crate::runtime::Option::map_option_borrowed(({
                                            let suffix_cap = suffix.clone();
                                            let suite_cap = suite.clone();
                                            Rc::new(move |xsa: List<Bound>| -> (List<Bound>, List<Lexeme>) {
                                            (xsa.clone(), append(suite_cap.clone(), suffix_cap.clone()))
                                            })
                                            }) as Rc<dyn Fn(List<Bound>) -> (List<Bound>, List<Lexeme>)>,
                                            &read_bounds(match ((fuel_capc.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capc.clone(), bsa.clone())), _ => panic!("non-exhaustive match")
                                            }
                                            }
                                            } else {
                                            Option::Some((identity::<List<Bound>>(List::nil()), ra.clone()))
                                            }, ({
                                            let gs_cap = gs.clone();
                                            let tr_capa = tr_cap.clone();
                                            let v_capb = v_capa.clone();
                                            let attrs_capc = attrs_capb.clone();
                                            let tab_capd = tab_capc.clone();
                                            let fuel_capd = fuel_capc.clone();
                                            let predicates_capb = predicates_capa.clone();
                                            Rc::new(move |ad: (List<Bound>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (bounds, rb) = ad.clone();
                                            crate::runtime::Option::bind_borrowed(&(*predicates_capb)(rb.clone()),
                                            ({
                                            let bounds_cap = bounds.clone();
                                            let gs_capa = gs_cap.clone();
                                            let tr_capb = tr_capa.clone();
                                            let v_capc = v_capb.clone();
                                            let attrs_capd = attrs_capc.clone();
                                            let tab_cape = tab_capd.clone();
                                            let fuel_cape = fuel_capd.clone();
                                            Rc::new(move |ae: (List<Wpred>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (ws, rc) = ae.clone();
                                            crate::runtime::Option::bind_borrowed(&take_block(rc.clone()),
                                            ({
                                            let ws_cap = ws.clone();
                                            let bounds_capa = bounds_cap.clone();
                                            let gs_capb = gs_capa.clone();
                                            let tr_capc = tr_capb.clone();
                                            let v_capd = v_capc.clone();
                                            let attrs_cape = attrs_capd.clone();
                                            let tab_capf = tab_cape.clone();
                                            let fuel_capf = fuel_cape.clone();
                                            Rc::new(move |af: (List<Lexeme>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (body, more) = af.clone();
                                            crate::runtime::Option::bind_borrowed(&read_many(match ((fuel_capf.clone(),
                                            <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, ({
                                            let tab_capg = tab_capf.clone();
                                            let fuel_capg = fuel_capf.clone();
                                            Rc::new(move |ag: List<Lexeme>| -> Option<(FnSig, List<Lexeme>)> {
                                            read_trait_method(match ((fuel_capg.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capg.clone(), ag.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(FnSig, List<Lexeme>)>>,
                                            body.clone()), ({
                                            let more_cap = more.clone();
                                            let ws_capa = ws_cap.clone();
                                            let bounds_capb = bounds_capa.clone();
                                            let gs_capc = gs_capb.clone();
                                            let tr_capd = tr_capc.clone();
                                            let v_cape = v_capd.clone();
                                            let attrs_capf = attrs_cape.clone();
                                            Rc::new(move |sigs: List<FnSig>| -> Option<(Item, List<Lexeme>)> {
                                            Option::Some((Item::ITrait(attrs_capf.clone(), v_cape.clone(),
                                            tr_capd.clone(), gs_capc.clone(), bounds_capb.clone(),
                                            ws_capa.clone(), sigs.clone()), more_cap.clone()))
                                            })
                                            }) as Rc<dyn Fn(List<FnSig>) -> Option<(Item, List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Wpred>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Bound>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Gparam>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<u64>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            } else {
                                            if (crate::Bytes::text_equal(tag.clone(), identity::<List<u8>>(List::literal(b"type"))) && list_all(
                                            Rc::new(move |ab: Attr| -> bool {
                                            crate::parser::is_allow_borrowed(&ab.clone())
                                            }) as Rc<dyn Fn(Attr) -> bool>, attrs_cap.clone())) {
                                            crate::runtime::Option::bind_borrowed(&(*name)(ys.clone()),
                                            ({
                                            let semicolon_cap = semicolon.clone();
                                            let v_cap = v.clone();
                                            let attrs_capa = attrs_cap.clone();
                                            let ty_cap = ty.clone();
                                            let predicates_cap = predicates.clone();
                                            let generic_cap = generic.clone();
                                            Rc::new(move |ab: (u64, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (n, r) = ab.clone();
                                            crate::runtime::Option::bind_borrowed(&(*generic_cap)(r.clone()),
                                            ({
                                            let semicolon_capa = semicolon_cap.clone();
                                            let n_cap = n;
                                            let v_capa = v_cap.clone();
                                            let attrs_capb = attrs_capa.clone();
                                            let ty_capa = ty_cap.clone();
                                            let predicates_capa = predicates_cap.clone();
                                            Rc::new(move |ac: (List<Gparam>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (gs, ra) = ac.clone();
                                            crate::runtime::Option::bind_borrowed(&(*predicates_capa)(ra.clone()),
                                            ({
                                            let semicolon_capb = semicolon_capa.clone();
                                            let gs_cap = gs.clone();
                                            let n_capa = n_cap;
                                            let v_capb = v_capa.clone();
                                            let attrs_capc = attrs_capb.clone();
                                            let ty_capb = ty_capa.clone();
                                            Rc::new(move |ad: (List<Wpred>, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (ws, rb) = ad.clone();
                                            crate::runtime::Option::bind_borrowed(&after_token(ty_sym(identity::<List<u8>>(List::literal(
                                            b"="))), rb.clone()), ({
                                            let semicolon_capc = semicolon_capb.clone();
                                            let ws_cap = ws.clone();
                                            let gs_capa = gs_cap.clone();
                                            let n_capb = n_capa;
                                            let v_capc = v_capb.clone();
                                            let attrs_capd = attrs_capc.clone();
                                            let ty_capc = ty_capb.clone();
                                            Rc::new(move |rhs: List<Lexeme>| -> Option<(Item, List<Lexeme>)> {
                                            crate::runtime::Option::bind_borrowed(&(*ty_capc)(rhs.clone()),
                                            ({
                                            let semicolon_capd = semicolon_capc.clone();
                                            let ws_capa = ws_cap.clone();
                                            let gs_capb = gs_capa.clone();
                                            let n_capc = n_capb;
                                            let v_capd = v_capc.clone();
                                            let attrs_cape = attrs_capd.clone();
                                            Rc::new(move |ae: (Ty, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (t, rc) = ae.clone();
                                            crate::runtime::Option::map_option_borrowed(({
                                            let t_cap = t.clone();
                                            let ws_capb = ws_capa.clone();
                                            let gs_capc = gs_capb.clone();
                                            let n_capd = n_capc;
                                            let v_cape = v_capd.clone();
                                            let attrs_capf = attrs_cape.clone();
                                            Rc::new(move |af: List<Lexeme>| -> (Item, List<Lexeme>) {
                                            (attributed_item(attrs_capf.clone(), Item::IAlias(v_cape.clone(),
                                            n_capd, gs_capc.clone(), ws_capb.clone(), t_cap.clone())),
                                            af.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> (Item, List<Lexeme>)>,
                                            &(*semicolon_capd)(rc.clone()))
                                            }
                                            })
                                            }) as Rc<dyn Fn((Ty, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Item, List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Wpred>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Gparam>, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            } else {
                                            if (crate::Bytes::text_equal(tag.clone(), identity::<List<u8>>(List::literal(b"const"))) && list_all(
                                            Rc::new(move |ab: Attr| -> bool {
                                            crate::parser::is_allow_borrowed(&ab.clone())
                                            }) as Rc<dyn Fn(Attr) -> bool>, attrs_cap.clone())) {
                                            crate::runtime::Option::bind_borrowed(&(*name)(ys.clone()),
                                            ({
                                            let semicolon_cap = semicolon.clone();
                                            let v_cap = v.clone();
                                            let attrs_capa = attrs_cap.clone();
                                            let tab_capb = tab_capa.clone();
                                            let ty_cap = ty.clone();
                                            Rc::new(move |ab: (u64, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (n, r) = ab.clone();
                                            crate::runtime::Option::bind_borrowed(&after_token(ty_sym(identity::<List<u8>>(List::literal(
                                            b":"))), r.clone()), ({
                                            let semicolon_capa = semicolon_cap.clone();
                                            let n_cap = n;
                                            let v_capa = v_cap.clone();
                                            let attrs_capb = attrs_capa.clone();
                                            let tab_capc = tab_capb.clone();
                                            let ty_capa = ty_cap.clone();
                                            Rc::new(move |tsa: List<Lexeme>| -> Option<(Item, List<Lexeme>)> {
                                            crate::runtime::Option::bind_borrowed(&(*ty_capa)(tsa.clone()),
                                            ({
                                            let semicolon_capb = semicolon_capa.clone();
                                            let n_capa = n_cap;
                                            let v_capb = v_capa.clone();
                                            let attrs_capc = attrs_capb.clone();
                                            let tab_capd = tab_capc.clone();
                                            Rc::new(move |ac: (Ty, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (t, ra) = ac.clone();
                                            crate::runtime::Option::bind_borrowed(&after_token(ty_sym(identity::<List<u8>>(List::literal(
                                            b"="))), ra.clone()), ({
                                            let semicolon_capc = semicolon_capb.clone();
                                            let t_cap = t.clone();
                                            let n_capb = n_capa;
                                            let v_capc = v_capb.clone();
                                            let attrs_capd = attrs_capc.clone();
                                            let tab_cape = tab_capd.clone();
                                            Rc::new(move |rhs: List<Lexeme>| -> Option<(Item, List<Lexeme>)> {
                                            crate::runtime::Option::bind_borrowed(&read_expr(expression_fuel(rhs.clone()),
                                            tab_cape.clone(), true, BigInt::ZERO, rhs.clone()), ({
                                            let semicolon_capd = semicolon_capc.clone();
                                            let t_capa = t_cap.clone();
                                            let n_capc = n_capb;
                                            let v_capd = v_capc.clone();
                                            let attrs_cape = attrs_capd.clone();
                                            Rc::new(move |ad: (Expr, List<Lexeme>)| -> Option<(Item,
                                            List<Lexeme>)> {
                                            {
                                            let (e, rb) = ad.clone();
                                            crate::runtime::Option::map_option_borrowed(({
                                            let e_cap = e.clone();
                                            let t_capb = t_capa.clone();
                                            let n_capd = n_capc;
                                            let v_cape = v_capd.clone();
                                            let attrs_capf = attrs_cape.clone();
                                            Rc::new(move |ae: List<Lexeme>| -> (Item, List<Lexeme>) {
                                            (attributed_item(attrs_capf.clone(), Item::IConst(v_cape.clone(),
                                            n_capd, t_capb.clone(), e_cap.clone())), ae.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> (Item, List<Lexeme>)>,
                                            &(*semicolon_capd)(rb.clone()))
                                            }
                                            })
                                            }) as Rc<dyn Fn((Expr, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Item, List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((Ty, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Item, List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(Item,
                                            List<Lexeme>)>>)
                                            } else {
                                            Option::<(Item, List<Lexeme>)>::None
                                            }
                                            }
                                            }
                                          }
                                        }
                                      }
                                    }
                                  }
                                }
                              }, Option::Some((Lexeme::Atom(LexKind::LiteralTok, _),
                                  _)) => Option::<(Item, List<Lexeme>)>::None, Option::Some((Lexeme::Atom(LexKind::PunctTok,
                                    _), _)) => Option::<(Item, List<Lexeme>)>::None, Option::Some((Lexeme::Atom(LexKind::CommentTok,
                                    _), _)) => Option::<(Item, List<Lexeme>)>::None, Option::Some((Lexeme::Group(_,
                                    _), _)) => Option::<(Item, List<Lexeme>)>::None, _ => panic!("non-exhaustive match")
                            }
                          }
                        })
                                })
                                    as Rc<
                                        dyn Fn((Vis, List<Lexeme>)) -> Option<(Item, List<Lexeme>)>,
                                    >,
                            )
                        }
                    },
                )
            })
                as Rc<dyn Fn((List<Attr>, List<Lexeme>)) -> Option<(Item, List<Lexeme>)>>,
        )
    }
}

pub fn call_node(tab: Symtab, e: Expr, args: List<Expr>) -> Ekind {
    {
        let (p0, b) = (e.clone(), args.clone());
        {
            let Expr::Expr(p1, _) = p0;
            match (*p1) {
                Ekind::ELit(_) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EVar(_) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EPath(refa, ts) => {
                    match (crate::Bytes::uncons(b.clone())) {
                        Option::<(Expr, List<Expr>)>::None => Ekind::ECall(
                            Box::new(e.clone()),
                            identity::<List<Ty>>(List::nil()),
                            Box::new(args.clone()),
                        ),
                        Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
                            Option::<(Expr, List<Expr>)>::None => {
                                let name = path_names(
                                    tab.clone(),
                                    crate::util::written_path_borrowed(&refa.clone()),
                                );
                                if (member(
                                    identity::<List<List<List<u8>>>>(List::cons(
                                        identity::<List<List<u8>>>(List::cons(
                                            identity::<List<u8>>(List::literal(b"std")),
                                            identity::<List<List<u8>>>(List::cons(
                                                identity::<List<u8>>(List::literal(b"convert")),
                                                identity::<List<List<u8>>>(List::cons(
                                                    identity::<List<u8>>(List::literal(
                                                        b"identity",
                                                    )),
                                                    identity::<List<List<u8>>>(List::nil()),
                                                )),
                                            )),
                                        )),
                                        identity::<List<List<List<u8>>>>(List::cons(
                                            identity::<List<List<u8>>>(List::cons(
                                                identity::<List<u8>>(List::nil()),
                                                identity::<List<List<u8>>>(List::cons(
                                                    identity::<List<u8>>(List::literal(b"std")),
                                                    identity::<List<List<u8>>>(List::cons(
                                                        identity::<List<u8>>(List::literal(
                                                            b"convert",
                                                        )),
                                                        identity::<List<List<u8>>>(List::cons(
                                                            identity::<List<u8>>(List::literal(
                                                                b"identity",
                                                            )),
                                                            identity::<List<List<u8>>>(List::nil()),
                                                        )),
                                                    )),
                                                )),
                                            )),
                                            identity::<List<List<List<u8>>>>(List::nil()),
                                        )),
                                    )),
                                    name.clone(),
                                )) {
                                    Ekind::EIdentity(
                                        crate::util::written_path_borrowed(&refa.clone()),
                                        ts.clone(),
                                        Box::new(y.clone()),
                                    )
                                } else {
                                    if (!null(ts.clone())) {
                                        Ekind::ECall(
                                            Box::new(e.clone()),
                                            identity::<List<Ty>>(List::nil()),
                                            Box::new(args.clone()),
                                        )
                                    } else {
                                        if (member(identity::<List<List<List<u8>>>>(List::cons(identity::<List<List<u8>>>(List::cons(
                              identity::<List<u8>>(List::literal(b"Box")), identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(
                                    List::literal(b"new")), identity::<List<List<u8>>>(List::nil()))))),
                          identity::<List<List<List<u8>>>>(List::cons(identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(
                                    List::literal(b"std")), identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(
                                          b"boxed")), identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"Box")),
                                          identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"new")),
                                            identity::<List<List<u8>>>(List::nil()))))))))), identity::<List<List<List<u8>>>>(List::cons(
                                  identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::nil()),
                                      identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"std")),
                                          identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"boxed")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"Box")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"new")),
                                            identity::<List<List<u8>>>(List::nil()))))))))))), identity::<List<List<List<u8>>>>(List::nil()))))))),
                      name.clone())) {
                    Ekind::EBoxNew(Option::Some(crate::util::written_path_borrowed(&refa.clone())),
                      Box::new(y.clone()))
                  } else {
                    if (member(identity::<List<List<List<u8>>>>(List::cons(identity::<List<List<u8>>>(List::cons(
                                identity::<List<u8>>(List::literal(b"Rc")), identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(
                                      List::literal(b"new")), identity::<List<List<u8>>>(List::nil()))))),
                            identity::<List<List<List<u8>>>>(List::cons(identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(
                                      List::literal(b"std")), identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(
                                            b"rc")), identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"Rc")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"new")),
                                            identity::<List<List<u8>>>(List::nil()))))))))), identity::<List<List<List<u8>>>>(List::cons(
                                    identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::nil()),
                                        identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"std")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"rc")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"Rc")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"new")),
                                            identity::<List<List<u8>>>(List::nil()))))))))))), identity::<List<List<List<u8>>>>(List::nil()))))))),
                        name.clone())) {
                      Ekind::ERcNew(Option::Some(crate::util::written_path_borrowed(&refa.clone())),
                        Box::new(y.clone()))
                    } else {
                      Ekind::ECall(Box::new(e.clone()), identity::<List<Ty>>(List::nil()),
                        Box::new(args.clone()))
                    }
                  }
                                    }
                                }
                            }
                            Option::Some((_, _)) => Ekind::ECall(
                                Box::new(e.clone()),
                                identity::<List<Ty>>(List::nil()),
                                Box::new(args.clone()),
                            ),
                            _ => panic!("non-exhaustive match"),
                        },
                        _ => panic!("non-exhaustive match"),
                    }
                }
                Ekind::EAssocPath(_, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::ETuple(_) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EArray(_) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::ECtor(_, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EStruct(_, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EField(_, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EIndex(_, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EUnOp(_, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EBinOp(_, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::ECast(_, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EBorrow(_, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::ECall(_, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EMethod(_, _, _, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::ETraitCall(_, _, _, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EIdentity(_, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EBoxNew(_, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::ERcNew(_, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EPanic(_) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EClosure(_, _, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EBlock(_) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EIf(_, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EIfLet(_, _, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EIfLetChain(_, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EMatch(_, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::ELoop(_) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EWhile(_, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EAssign(_, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                Ekind::EAssignOp(_, _, _) => Ekind::ECall(
                    Box::new(e.clone()),
                    identity::<List<Ty>>(List::nil()),
                    Box::new(args.clone()),
                ),
                _ => panic!("non-exhaustive match"),
            }
        }
    }
}

pub fn expr_node(k: Ekind) -> Expr {
    Expr::Expr(Box::new(k.clone()), Option::<Ty>::None)
}

pub fn member_of(tab: Symtab, x1: Lexeme) -> Option<Member> {
    crate::parser::member_of_borrowed(&tab, &x1)
}

pub(crate) fn member_of_borrowed(tab: &Symtab, x1: &Lexeme) -> Option<Member> {
    match ((tab, x1)) {
        (tab, Lexeme::Atom(LexKind::NameTok, n)) => {
            if (decl_name((*n).clone())) {
                crate::runtime::Option::map_option_borrowed(
                    Rc::new(move |a: u64| -> Member { Member::NamedField(a) })
                        as Rc<dyn Fn(u64) -> Member>,
                    &symbol((*tab).clone(), (*n).clone()),
                )
            } else {
                Option::<Member>::None
            }
        }
        (_, Lexeme::Atom(LexKind::LiteralTok, n)) => match (decode_integer((*n).clone())) {
            Option::<(BigInt, Option<IntTy>)>::None => Option::<Member>::None,
            Option::Some((i, Option::<IntTy>::None)) => {
                crate::runtime::Option::map_option_borrowed(
                    Rc::new(move |a: u64| -> Member { Member::TupleIdx(a) })
                        as Rc<dyn Fn(u64) -> Member>,
                    &crate::RustLight_Index::checked(nat(i)),
                )
            }
            Option::Some((_, Option::Some(_))) => Option::<Member>::None,
            _ => panic!("non-exhaustive match"),
        },
        (_, Lexeme::Atom(LexKind::PunctTok, _)) => Option::<Member>::None,
        (_, Lexeme::Atom(LexKind::CommentTok, _)) => Option::<Member>::None,
        (_, Lexeme::Group(_, _)) => Option::<Member>::None,
    }
}

pub fn starts_block_expression(xa: List<Lexeme>) -> bool {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => false,
        Option::Some((Lexeme::Atom(LexKind::NameTok, x2ba), _)) => member(
            identity::<List<List<u8>>>(List::cons(
                identity::<List<u8>>(List::literal(b"if")),
                identity::<List<List<u8>>>(List::cons(
                    identity::<List<u8>>(List::literal(b"match")),
                    identity::<List<List<u8>>>(List::cons(
                        identity::<List<u8>>(List::literal(b"loop")),
                        identity::<List<List<u8>>>(List::cons(
                            identity::<List<u8>>(List::literal(b"while")),
                            identity::<List<List<u8>>>(List::nil()),
                        )),
                    )),
                )),
            )),
            x2ba.clone(),
        ),
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => false,
        Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => false,
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => false,
        Option::Some((Lexeme::Group(Delim::Round, _), _)) => false,
        Option::Some((Lexeme::Group(Delim::Square, _), _)) => false,
        Option::Some((Lexeme::Group(Delim::Curly, _), _)) => true,
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_statement_expr(
    prefix: Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
    suffix: Rc<dyn Fn(Expr, List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
    ts: List<Lexeme>,
) -> Option<(Expr, List<Lexeme>)> {
    bind(
        (*prefix)(ts.clone()),
        ({
            let suffix_cap = suffix;
            let ts_cap = ts.clone();
            Rc::new(
                move |a: (Expr, List<Lexeme>)| -> Option<(Expr, List<Lexeme>)> {
                    {
                        let (e, rest) = a.clone();
                        if (starts_block_expression(ts_cap.clone())
                            && !ty_starts(
                                ty_sym(identity::<List<u8>>(List::literal(b"."))),
                                rest.clone(),
                            ))
                        {
                            Option::Some((e.clone(), rest.clone()))
                        } else {
                            (*suffix_cap)(e.clone(), rest.clone())
                        }
                    }
                },
            )
        }) as Rc<dyn Fn((Expr, List<Lexeme>)) -> Option<(Expr, List<Lexeme>)>>,
    )
}

pub fn tuple_index_receiver(x0: Expr) -> bool {
    {
        let Expr::Expr(p0, _) = x0;
        match (*p0) {
            Ekind::ELit(p0a) => match (p0a) {
                Lit::LInt(_, _) => false,
                Lit::LUnit => true,
                Lit::LBool(_) => true,
                Lit::LChar(_) => true,
                Lit::LByte(_) => true,
                Lit::LStr(_) => true,
                Lit::LByteStr(_) => true,
                _ => panic!("non-exhaustive match"),
            },
            Ekind::EVar(_) => true,
            Ekind::EPath(_, _) => true,
            Ekind::EAssocPath(_, _, _) => true,
            Ekind::ETuple(_) => true,
            Ekind::EArray(_) => true,
            Ekind::ECtor(_, _, _) => true,
            Ekind::EStruct(_, _, _) => true,
            Ekind::EField(_, _) => true,
            Ekind::EIndex(_, _) => true,
            Ekind::EUnOp(_, _) => true,
            Ekind::EBinOp(_, _, _) => true,
            Ekind::ECast(_, _) => true,
            Ekind::EBorrow(_, _) => true,
            Ekind::ECall(_, _, _) => true,
            Ekind::EMethod(_, _, _, _, _) => true,
            Ekind::ETraitCall(_, _, _, _, _) => true,
            Ekind::EIdentity(_, _, _) => true,
            Ekind::EBoxNew(_, _) => true,
            Ekind::ERcNew(_, _) => true,
            Ekind::EPanic(_) => true,
            Ekind::EClosure(_, _, _, _) => true,
            Ekind::EBlock(_) => true,
            Ekind::EIf(_, _, _) => true,
            Ekind::EIfLet(_, _, _, _) => true,
            Ekind::EIfLetChain(_, _, _) => true,
            Ekind::EMatch(_, _) => true,
            Ekind::ELoop(_) => true,
            Ekind::EWhile(_, _) => true,
            Ekind::EAssign(_, _) => true,
            Ekind::EAssignOp(_, _, _) => true,
            _ => panic!("non-exhaustive match"),
        }
    }
}

pub fn delimited_list<A>(
    k: BigInt,
    reader: Rc<dyn Fn(List<Lexeme>) -> Option<(A, List<Lexeme>)>>,
    ts: List<Lexeme>,
) -> Option<(List<A>, List<Lexeme>)>
where
    A: Clone + 'static,
{
    if (k.clone() == BigInt::ZERO) {
        if (null(ts.clone())) {
            Option::Some((
                identity::<List<A>>(List::nil()),
                identity::<List<Lexeme>>(List::nil()),
            ))
        } else {
            Option::<(List<A>, List<Lexeme>)>::None
        }
    } else {
        if (null(ts.clone())) {
            Option::Some((
                identity::<List<A>>(List::nil()),
                identity::<List<Lexeme>>(List::nil()),
            ))
        } else {
            bind(
                (*reader)(ts.clone()),
                ({
                    let reader_cap = reader.clone();
                    Rc::new(
                        move |a: (A, List<Lexeme>)| -> Option<(List<A>, List<Lexeme>)> {
                            {
                                let (item, rest) = a.clone();
                                if (ty_starts(
                                    ty_sym(identity::<List<u8>>(List::literal(b","))),
                                    rest.clone(),
                                )) {
                                    crate::runtime::Option::map_option_borrowed(
                                        ({
                                            let item_cap = item.clone();
                                            Rc::new(move |aa: (List<A>, List<Lexeme>)| -> (List<A>,
                              List<Lexeme>) {
                              apfst(({
                                    let item_capa = item_cap.clone();
                                    Rc::new(move |ab: List<A>| -> List<A> {
                                        identity::<List<A>>(List::cons(item_capa.clone(), ab.clone()))
                                      })
                                  }) as Rc<dyn Fn(List<A>) -> List<A>>, aa.clone())
                            })
                                        })
                                            as Rc<
                                                dyn Fn(
                                                    (List<A>, List<Lexeme>),
                                                )
                                                    -> (List<A>, List<Lexeme>),
                                            >,
                                        &delimited_list(
                                            match ((k.clone(), <BigInt as One>::one().clone())) {
                                                (m, n) => {
                                                    if (m <= n) {
                                                        BigInt::ZERO
                                                    } else {
                                                        m - n
                                                    }
                                                }
                                            },
                                            reader_cap.clone(),
                                            tl(rest.clone()),
                                        ),
                                    )
                                } else {
                                    Option::Some((
                                        identity::<List<A>>(List::cons(
                                            item.clone(),
                                            identity::<List<A>>(List::nil()),
                                        )),
                                        rest.clone(),
                                    ))
                                }
                            }
                        },
                    )
                })
                    as Rc<dyn Fn((A, List<Lexeme>)) -> Option<(List<A>, List<Lexeme>)>>,
            )
        }
    }
}

pub fn read_if_let(
    fuel: BigInt,
    tab: Symtab,
    rhs: Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
    ts: List<Lexeme>,
) -> Option<((Pat, Expr), List<Lexeme>)> {
    {
        let (lhs, tail) = split_plain(
            ty_sym(identity::<List<u8>>(List::literal(b"="))),
            ts.clone(),
        );
        crate::runtime::Option::bind_borrowed(
            &read_pattern(fuel, tab.clone(), lhs.clone()),
            ({
                let rhs_cap = rhs;
                let tail_cap = tail.clone();
                Rc::new(move |p: Pat| -> Option<((Pat, Expr), List<Lexeme>)> {
                    crate::runtime::Option::bind_borrowed(
                        &after_token(
                            ty_sym(identity::<List<u8>>(List::literal(b"="))),
                            tail_cap.clone(),
                        ),
                        ({
                            let rhs_capa = rhs_cap.clone();
                            let p_cap = p.clone();
                            Rc::new(
                                move |value: List<Lexeme>| -> Option<((Pat, Expr), List<Lexeme>)> {
                                    crate::runtime::Option::map_option_borrowed(
                                        ({
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |a: (Expr, List<Lexeme>)| -> ((Pat, Expr),
                                  List<Lexeme>) {
                                  {
                                    let (e, aa) = a.clone();
                                    ((p_capa.clone(), e.clone()), aa.clone())
                                  }
                                })
                                        })
                                            as Rc<
                                                dyn Fn(
                                                    (Expr, List<Lexeme>),
                                                )
                                                    -> ((Pat, Expr), List<Lexeme>),
                                            >,
                                        &(*rhs_capa)(value.clone()),
                                    )
                                },
                            )
                        })
                            as Rc<dyn Fn(List<Lexeme>) -> Option<((Pat, Expr), List<Lexeme>)>>,
                    )
                })
            }) as Rc<dyn Fn(Pat) -> Option<((Pat, Expr), List<Lexeme>)>>,
        )
    }
}

pub fn read_if_clause(
    fuel: BigInt,
    tab: Symtab,
    rhs: Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
    ts: List<Lexeme>,
) -> Option<((Option<Pat>, Expr), List<Lexeme>)> {
    if (ty_starts(
        token_name(identity::<List<u8>>(List::literal(b"let"))),
        ts.clone(),
    )) {
        crate::runtime::Option::map_option_borrowed(
            Rc::new(
                move |a: ((Pat, Expr), List<Lexeme>)| -> ((Option<Pat>, Expr), List<Lexeme>) {
                    apfst(
                        Rc::new(move |aa: (Pat, Expr)| -> (Option<Pat>, Expr) {
                            apfst(
                                Rc::new(move |ab: Pat| -> Option<Pat> { Option::Some(ab.clone()) })
                                    as Rc<dyn Fn(Pat) -> Option<Pat>>,
                                aa.clone(),
                            )
                        })
                            as Rc<dyn Fn((Pat, Expr)) -> (Option<Pat>, Expr)>,
                        a.clone(),
                    )
                },
            )
                as Rc<dyn Fn(((Pat, Expr), List<Lexeme>)) -> ((Option<Pat>, Expr), List<Lexeme>)>,
            &read_if_let(fuel, tab.clone(), rhs.clone(), tl(ts.clone())),
        )
    } else {
        crate::runtime::Option::map_option_borrowed(
            Rc::new(
                move |a: (Expr, List<Lexeme>)| -> ((Option<Pat>, Expr), List<Lexeme>) {
                    apfst(
                        Rc::new(move |aa: Expr| -> (Option<Pat>, Expr) {
                            (Option::<Pat>::None, aa.clone())
                        }) as Rc<dyn Fn(Expr) -> (Option<Pat>, Expr)>,
                        a.clone(),
                    )
                },
            )
                as Rc<dyn Fn((Expr, List<Lexeme>)) -> ((Option<Pat>, Expr), List<Lexeme>)>,
            &(*rhs)(ts.clone()),
        )
    }
}

pub fn read_if_chain(
    k: BigInt,
    clause: Rc<dyn Fn(List<Lexeme>) -> Option<((Option<Pat>, Expr), List<Lexeme>)>>,
    ts: List<Lexeme>,
) -> Option<(List<(Option<Pat>, Expr)>, List<Lexeme>)> {
    if (k.clone() == BigInt::ZERO) {
        Option::<(List<(Option<Pat>, Expr)>, List<Lexeme>)>::None
    } else {
        bind(
            (*clause)(ts.clone()),
            ({
                let clause_cap = clause.clone();
                Rc::new(move |a: ((Option<Pat>, Expr), List<Lexeme>)| -> Option<(List<(Option<Pat>,
                Expr)>, List<Lexeme>)> {
              {
                let (c, rest) = a.clone();
                if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"&&"))),
                    rest.clone())) {
                  crate::runtime::Option::map_option_borrowed(({
                        let c_cap = c.clone();
                        Rc::new(move |aa: (List<(Option<Pat>, Expr)>, List<Lexeme>)| -> (List<(Option<Pat>,
                              Expr)>, List<Lexeme>) {
                            apfst(({
                                  let c_capa = c_cap.clone();
                                  Rc::new(move |ab: List<(Option<Pat>, Expr)>| -> List<(Option<Pat>,
                                      Expr)> {
                                      identity::<List<(Option<Pat>, Expr)>>(List::cons(c_capa.clone(),
                                          ab.clone()))
                                    })
                                }) as Rc<dyn Fn(List<(Option<Pat>, Expr)>) -> List<(Option<Pat>,
                                Expr)>>, aa.clone())
                          })
                      }) as Rc<dyn Fn((List<(Option<Pat>, Expr)>, List<Lexeme>)) -> (List<(Option<Pat>,
                        Expr)>, List<Lexeme>)>, &read_if_chain(match ((k.clone(),
                          <BigInt as One>::one().clone())) {
                        (m, n) => if (m <= n) {
                          BigInt::ZERO
                        } else {
                          m - n
                        }
                      }, clause_cap.clone(), tl(rest.clone())))
                } else {
                  Option::Some((identity::<List<(Option<Pat>, Expr)>>(List::cons(c.clone(),
                          identity::<List<(Option<Pat>, Expr)>>(List::nil()))),
                      rest.clone()))
                }
              }
            })
            })
                as Rc<
                    dyn Fn(
                        ((Option<Pat>, Expr), List<Lexeme>),
                    )
                        -> Option<(List<(Option<Pat>, Expr)>, List<Lexeme>)>,
                >,
        )
    }
}

pub fn read_if_condition(
    fuel: BigInt,
    tab: Symtab,
    condition: Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
    clause_value: Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
    ts: List<Lexeme>,
) -> Option<(Rc<dyn Fn(Blk, Option<Expr>) -> Ekind>, List<Lexeme>)> {
    let single = if (ty_starts(
        token_name(identity::<List<u8>>(List::literal(b"let"))),
        ts.clone(),
    )) {
        crate::runtime::Option::map_option_borrowed(Rc::new(move |a: ((Pat,
            Expr), List<Lexeme>)| -> (Rc<dyn Fn(Blk, Option<Expr>) -> Ekind>,
          List<Lexeme>) {
          {
            let (aa, b) = a.clone();
            (*({
                  let (p, e) = aa.clone();
                  ({
                      let e_cap = e.clone();
                      let p_cap = p.clone();
                      Rc::new(move |ab: List<Lexeme>| -> (Rc<dyn Fn(Blk, Option<Expr>) -> Ekind>,
                          List<Lexeme>) {
                          (({
                                let e_capa = e_cap.clone();
                                let p_capa = p_cap.clone();
                                Rc::new(move |ac: Blk, ba: Option<Expr>| -> Ekind {
                                    Ekind::EIfLet(p_capa.clone(), Box::new(e_capa.clone()),
                                      Box::new(ac.clone()), Box::new(ba.clone()))
                                  })
                              }) as Rc<dyn Fn(Blk, Option<Expr>) -> Ekind>, ab.clone())
                        })
                    }) as Rc<dyn Fn(List<Lexeme>) -> (Rc<dyn Fn(Blk, Option<Expr>) -> Ekind>,
                    List<Lexeme>)>
                }))(b.clone())
          }
        }) as Rc<dyn Fn(((Pat, Expr), List<Lexeme>)) -> (Rc<dyn Fn(Blk,
          Option<Expr>) -> Ekind>, List<Lexeme>)>, &read_if_let(fuel.clone(),
        tab.clone(), condition.clone(), tl(ts.clone())))
    } else {
        crate::runtime::Option::map_option_borrowed(Rc::new(move |a: (Expr,
          List<Lexeme>)| -> (Rc<dyn Fn(Blk, Option<Expr>) -> Ekind>,
          List<Lexeme>) {
          apfst(Rc::new(move |boundary_arg: Expr| {
                ({
                    let boundary_arg_cap = boundary_arg.clone();
                    Rc::new(move |boundary_arh: Blk, boundary_ari: Option<Expr>| -> Ekind {
                        Ekind::EIf(Box::new(boundary_arg_cap.clone()), Box::new(boundary_arh.clone()),
                          Box::new(boundary_ari.clone()))
                      })
                  }) as Rc<dyn Fn(Blk, Option<Expr>) -> Ekind>
              }) as Rc<dyn Fn(Expr) -> Rc<dyn Fn(Blk, Option<Expr>) -> Ekind>>,
            a.clone())
        }) as Rc<dyn Fn((Expr, List<Lexeme>)) -> (Rc<dyn Fn(Blk,
          Option<Expr>) -> Ekind>, List<Lexeme>)>, &(*condition)(ts.clone()))
    };
    if (list_ex(
        Rc::new(move |a: Lexeme| -> bool {
            <Lexeme as Equal>::equal(
                token_name(identity::<List<u8>>(List::literal(b"let"))),
                a.clone(),
            )
        }) as Rc<dyn Fn(Lexeme) -> bool>,
        ts.clone(),
    )) {
        match (read_if_chain(
            suc(size_list(ts.clone())),
            ({
                let clause_value_cap = clause_value;
                let tab_cap = tab.clone();
                Rc::new(
                    move |a: List<Lexeme>| -> Option<((Option<Pat>, Expr), List<Lexeme>)> {
                        read_if_clause(
                            fuel.clone(),
                            tab_cap.clone(),
                            clause_value_cap.clone(),
                            a.clone(),
                        )
                    },
                )
            })
                as Rc<dyn Fn(List<Lexeme>) -> Option<((Option<Pat>, Expr), List<Lexeme>)>>,
            ts.clone(),
        )) {
            Option::<(List<(Option<Pat>, Expr)>, List<Lexeme>)>::None => single.clone(),
            Option::Some((cs, rest)) => {
                if (<BigInt as One>::one() < size_list(cs.clone())
                    && list_ex(
                        Rc::new(move |a: (Option<Pat>, Expr)| -> bool {
                            {
                                let (p, _) = a.clone();
                                !crate::runtime::Option::is_none_borrowed(&p.clone())
                            }
                        }) as Rc<dyn Fn((Option<Pat>, Expr)) -> bool>,
                        cs.clone(),
                    ))
                {
                    Option::Some((
                        ({
                            let cs_cap = cs.clone();
                            Rc::new(move |a: Blk, b: Option<Expr>| -> Ekind {
                                Ekind::EIfLetChain(
                                    Box::new(cs_cap.clone()),
                                    Box::new(a),
                                    Box::new(b.clone()),
                                )
                            })
                        }) as Rc<dyn Fn(Blk, Option<Expr>) -> Ekind>,
                        rest.clone(),
                    ))
                } else {
                    single.clone()
                }
            }
            _ => panic!("non-exhaustive match"),
        }
    } else {
        single.clone()
    }
}

pub fn read_trait_call(
    fuel: BigInt,
    tab: Symtab,
    args: Rc<dyn Fn(List<Lexeme>) -> Option<(List<Expr>, List<Lexeme>)>>,
    ts: List<Lexeme>,
) -> Option<(Expr, List<Lexeme>)> {
    crate::runtime::Option::bind_borrowed(
        &ty_open_angles(ts.clone()),
        ({
            let args_cap = args;
            let tab_cap = tab.clone();
            Rc::new(
                move |a: (List<Lexeme>, List<Lexeme>)| -> Option<(Expr, List<Lexeme>)> {
                    {
                        let (head, after) = a.clone();
                        match (crate::Bytes::uncons(ty_parts(
                            token_name(identity::<List<u8>>(List::literal(b"as"))),
                            head.clone(),
                        ))) {
                            Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => {
                                Option::<(Expr, List<Lexeme>)>::None
                            }
                            Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
                                Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => {
                                    Option::<(Expr, List<Lexeme>)>::None
                                }
                                Option::Some((ya, ysa)) => {
                                    match (crate::Bytes::uncons(ysa.clone())) {
                                        Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => bind(
                                            whole(
                                                ({
                                                    let tab_capa = tab_cap.clone();
                                                    let fuel_capa = fuel.clone();
                                                    Rc::new(move |aa: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                read_type(fuel_capa.clone(), tab_capa.clone(), aa.clone())
                              })
                                                })
                                                    as Rc<
                                                        dyn Fn(
                                                            List<Lexeme>,
                                                        )
                                                            -> Option<(Ty, List<Lexeme>)>,
                                                    >,
                                                y.clone(),
                                            ),
                                            ({
                                                let args_capa = args_cap.clone();
                                                let fuel_capa = fuel.clone();
                                                let after_cap = after.clone();
                                                let ya_cap = ya.clone();
                                                let tab_capa = tab_cap.clone();
                                                Rc::new(move |target: Ty| -> Option<(Expr, List<Lexeme>)> {
                              bind(whole(({
                                      let tab_capb = tab_capa.clone();
                                      Rc::new(move |aa: List<Lexeme>| -> Option<(List<u64>,
                                          List<Lexeme>)> {
                                          read_path(tab_capb.clone(), aa.clone())
                                        })
                                    }) as Rc<dyn Fn(List<Lexeme>) -> Option<(List<u64>, List<Lexeme>)>>,
                                  ya_cap.clone()), ({
                                    let args_capb = args_capa.clone();
                                    let target_cap = target.clone();
                                    let fuel_capb = fuel_capa.clone();
                                    let tab_capb = tab_capa.clone();
                                    let after_capa = after_cap.clone();
                                    Rc::new(move |traita: List<u64>| -> Option<(Expr, List<Lexeme>)> {
                                        crate::runtime::Option::bind_borrowed(&after_token(ty_sym(identity::<List<u8>>(List::literal(
                                            b"::"))), after_capa.clone()), ({
                                            let args_capc = args_capb.clone();
                                            let target_capa = target_cap.clone();
                                            let trait_cap = traita.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            let tab_capc = tab_capb.clone();
                                            Rc::new(move |tail: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                                            bind(take_name(tab_capc.clone(), tail.clone()), ({
                                            let args_capd = args_capc.clone();
                                            let target_capb = target_capa.clone();
                                            let trait_capa = trait_cap.clone();
                                            let tab_capd = tab_capc.clone();
                                            let fuel_capd = fuel_capc.clone();
                                            Rc::new(move |aa: (u64, List<Lexeme>)| -> Option<(Expr,
                                            List<Lexeme>)> {
                                            {
                                            let (name, rest) = aa.clone();
                                            crate::runtime::Option::bind_borrowed(&generic_args(fuel_capd.clone(),
                                            tab_capd.clone(), rest.clone()), ({
                                            let args_cape = args_capd.clone();
                                            let name_cap = name;
                                            let target_capc = target_capb.clone();
                                            let trait_capb = trait_capa.clone();
                                            Rc::new(move |ab: (List<Ty>, List<Lexeme>)| -> Option<(Expr,
                                            List<Lexeme>)> {
                                            {
                                            let (tys, xs) = ab.clone();
                                            match (crate::Bytes::uncons(xs.clone())) {
                                            Option::<(Lexeme, List<Lexeme>)>::None => Option::<(Expr,
                                            List<Lexeme>)>::None, Option::Some((Lexeme::Atom(_, _),
                                            _)) => Option::<(Expr, List<Lexeme>)>::None, Option::Some((Lexeme::Group(Delim::Round,
                                            p0), ysb)) => {
                                            let body = *p0;
                                            crate::runtime::Option::map_option_borrowed(({
                                            let ys_cap = ysb.clone();
                                            let tys_cap = tys.clone();
                                            let name_capa = name_cap;
                                            let target_capd = target_capc.clone();
                                            let trait_capc = trait_capb.clone();
                                            Rc::new(move |xsa: List<Expr>| -> (Expr, List<Lexeme>) {
                                            (expr_node(Ekind::ETraitCall(trait_capc.clone(), target_capd.clone(),
                                            name_capa, tys_cap.clone(), Box::new(xsa.clone()))),
                                            ys_cap.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Expr>) -> (Expr, List<Lexeme>)>,
                                            &whole(args_cape.clone(), body.clone()))
                                            }, Option::Some((Lexeme::Group(Delim::Square, _), _)) => Option::<(Expr,
                                            List<Lexeme>)>::None, Option::Some((Lexeme::Group(Delim::Curly,
                                            _), _)) => Option::<(Expr, List<Lexeme>)>::None, _ => panic!("non-exhaustive match")
                                            }
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<(Expr,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(Expr,
                                            List<Lexeme>)>>)
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>)
                                      })
                                  }) as Rc<dyn Fn(List<u64>) -> Option<(Expr, List<Lexeme>)>>)
                            })
                                            })
                                                as Rc<dyn Fn(Ty) -> Option<(Expr, List<Lexeme>)>>,
                                        ),
                                        Option::Some((_, _)) => {
                                            Option::<(Expr, List<Lexeme>)>::None
                                        }
                                        _ => panic!("non-exhaustive match"),
                                    }
                                }
                                _ => panic!("non-exhaustive match"),
                            },
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                },
            )
        }) as Rc<dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<(Expr, List<Lexeme>)>>,
    )
}

pub fn take_block(ts: List<Lexeme>) -> Option<(List<Lexeme>, List<Lexeme>)> {
    match (crate::Bytes::uncons(ts.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => Option::<(List<Lexeme>, List<Lexeme>)>::None,
        Option::Some((Lexeme::Atom(_, _), _)) => Option::<(List<Lexeme>, List<Lexeme>)>::None,
        Option::Some((Lexeme::Group(Delim::Round, _), _)) => {
            Option::<(List<Lexeme>, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Group(Delim::Square, _), _)) => {
            Option::<(List<Lexeme>, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Group(Delim::Curly, p0), ys)) => {
            let body = *p0;
            Option::Some((body.clone(), ys.clone()))
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn make_path_expr(x0: Symtab, p: List<u64>, tys: List<Ty>) -> Expr {
    crate::parser::make_path_expr_borrowed(&x0, p, tys)
}

pub(crate) fn make_path_expr_borrowed(x0: &Symtab, p: List<u64>, tys: List<Ty>) -> Expr {
    {
        let (a, b) = (p.clone(), tys.clone());
        match (crate::Bytes::uncons(a.clone())) {
            Option::<(u64, List<u64>)>::None => expr_node(Ekind::EPath(
                PathRef::PathRef(p.clone(), Option::<List<u64>>::None),
                tys.clone(),
            )),
            Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
                Option::<(u64, List<u64>)>::None => match (crate::Bytes::uncons(b.clone())) {
                    Option::<(Ty, List<Ty>)>::None => expr_node(Ekind::EVar(Ident::Raw(y))),
                    Option::Some((_, _)) => expr_node(Ekind::EPath(
                        PathRef::PathRef(p.clone(), Option::<List<u64>>::None),
                        tys.clone(),
                    )),
                    _ => panic!("non-exhaustive match"),
                },
                Option::Some((_, _)) => expr_node(Ekind::EPath(
                    PathRef::PathRef(p.clone(), Option::<List<u64>>::None),
                    tys.clone(),
                )),
                _ => panic!("non-exhaustive match"),
            },
            _ => panic!("non-exhaustive match"),
        }
    }
}

pub fn read_closure_param(
    fuel: BigInt,
    tab: Symtab,
    ts: List<Lexeme>,
) -> Option<(Pat, Option<Ty>)> {
    match (crate::Bytes::uncons(ty_parts(
        ty_sym(identity::<List<u8>>(List::literal(b":"))),
        ts.clone(),
    ))) {
        Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => Option::<(Pat, Option<Ty>)>::None,
        Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
            Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => {
                crate::runtime::Option::map_option_borrowed(
                    Rc::new(move |pat: Pat| -> (Pat, Option<Ty>) {
                        (pat.clone(), Option::<Ty>::None)
                    }) as Rc<dyn Fn(Pat) -> (Pat, Option<Ty>)>,
                    &read_pattern(fuel, tab.clone(), y.clone()),
                )
            }
            Option::Some((_, ysa)) => match (crate::Bytes::uncons(ysa.clone())) {
                Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => {
                    crate::runtime::Option::map_option_borrowed(
                        Rc::new(move |a: (Pat, Ty)| -> (Pat, Option<Ty>) {
                            apsnd(
                                Rc::new(move |aa: Ty| -> Option<Ty> { Option::Some(aa.clone()) })
                                    as Rc<dyn Fn(Ty) -> Option<Ty>>,
                                a.clone(),
                            )
                        }) as Rc<dyn Fn((Pat, Ty)) -> (Pat, Option<Ty>)>,
                        &read_param(fuel, tab.clone(), ts.clone()),
                    )
                }
                Option::Some((_, _)) => Option::<(Pat, Option<Ty>)>::None,
                _ => panic!("non-exhaustive match"),
            },
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_closure_body(
    parse: Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
    ret: Option<Ty>,
    ts: List<Lexeme>,
) -> Option<(Expr, List<Lexeme>)> {
    match (ret.clone()) {
        Option::<Ty>::None => (*parse)(ts.clone()),
        Option::Some(_) => match (crate::Bytes::uncons(ts.clone())) {
            Option::<(Lexeme, List<Lexeme>)>::None => Option::<(Expr, List<Lexeme>)>::None,
            Option::Some((Lexeme::Atom(_, _), _)) => Option::<(Expr, List<Lexeme>)>::None,
            Option::Some((Lexeme::Group(Delim::Round, _), _)) => {
                Option::<(Expr, List<Lexeme>)>::None
            }
            Option::Some((Lexeme::Group(Delim::Square, _), _)) => {
                Option::<(Expr, List<Lexeme>)>::None
            }
            Option::Some((Lexeme::Group(Delim::Curly, p0), ys)) => {
                let inner = *p0;
                crate::runtime::Option::map_option_borrowed(
                    ({
                        let ys_cap = ys.clone();
                        Rc::new(move |e: Expr| -> (Expr, List<Lexeme>) {
                            (e.clone(), ys_cap.clone())
                        })
                    }) as Rc<dyn Fn(Expr) -> (Expr, List<Lexeme>)>,
                    &whole(
                        parse.clone(),
                        identity::<List<Lexeme>>(List::cons(
                            Lexeme::Group(Delim::Curly, Box::new(inner.clone())),
                            identity::<List<Lexeme>>(List::nil()),
                        )),
                    ),
                )
            }
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_closure(
    fuel: BigInt,
    tab: Symtab,
    parse: Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
    moved: bool,
    ts: List<Lexeme>,
) -> Option<(Expr, List<Lexeme>)> {
    crate::runtime::Option::bind_borrowed(
        &(if (ty_starts(
            ty_sym(identity::<List<u8>>(List::literal(b"||"))),
            ts.clone(),
        )) {
            Option::Some((identity::<List<Lexeme>>(List::nil()), tl(ts.clone())))
        } else {
            if (ty_starts(
                ty_sym(identity::<List<u8>>(List::literal(b"|"))),
                ts.clone(),
            )) {
                {
                    let (p, xs) = split_plain(
                        ty_sym(identity::<List<u8>>(List::literal(b"|"))),
                        tl(ts.clone()),
                    );
                    match (crate::Bytes::uncons(xs.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => {
                            Option::<(List<Lexeme>, List<Lexeme>)>::None
                        }
                        Option::Some((_, ys)) => Option::Some((p.clone(), ys.clone())),
                        _ => panic!("non-exhaustive match"),
                    }
                }
            } else {
                Option::<(List<Lexeme>, List<Lexeme>)>::None
            }
        }),
        ({
            let moved_cap = moved;
            let parse_cap = parse;
            let tab_cap = tab.clone();
            Rc::new(
                move |a: (List<Lexeme>, List<Lexeme>)| -> Option<(Expr, List<Lexeme>)> {
                    {
                        let (raw, tail) = a.clone();
                        bind(
                            ty_map_options(
                                ({
                                    let tab_capa = tab_cap.clone();
                                    let fuel_capa = fuel.clone();
                                    Rc::new(move |aa: List<Lexeme>| -> Option<(Pat, Option<Ty>)> {
                                        read_closure_param(
                                            fuel_capa.clone(),
                                            tab_capa.clone(),
                                            aa.clone(),
                                        )
                                    })
                                })
                                    as Rc<dyn Fn(List<Lexeme>) -> Option<(Pat, Option<Ty>)>>,
                                ty_csv(raw.clone()),
                            ),
                            ({
                                let moved_capa = moved_cap;
                                let parse_capa = parse_cap.clone();
                                let tab_capa = tab_cap.clone();
                                let fuel_capa = fuel.clone();
                                let tail_cap = tail.clone();
                                Rc::new(move |args: List<(Pat, Option<Ty>)>| -> Option<(Expr,
                        List<Lexeme>)> {
                        crate::runtime::Option::bind_borrowed(&(if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(
                                      b"->"))), tail_cap.clone())) {
                              crate::runtime::Option::map_option_borrowed(Rc::new(move |aa: (Ty,
                                    List<Lexeme>)| -> (Option<Ty>, List<Lexeme>) {
                                    apfst(Rc::new(move |ab: Ty| -> Option<Ty> {
                                          Option::Some(ab.clone())
                                        }) as Rc<dyn Fn(Ty) -> Option<Ty>>, aa.clone())
                                  }) as Rc<dyn Fn((Ty, List<Lexeme>)) -> (Option<Ty>, List<Lexeme>)>,
                                &read_type(fuel_capa.clone(), tab_capa.clone(), tl(tail_cap.clone())))
                            } else {
                              Option::Some((Option::<Ty>::None, tail_cap.clone()))
                            }), ({
                              let args_cap = args.clone();
                              let moved_capb = moved_capa;
                              let parse_capb = parse_capa.clone();
                              Rc::new(move |aa: (Option<Ty>, List<Lexeme>)| -> Option<(Expr,
                                  List<Lexeme>)> {
                                  {
                                    let (ret, more) = aa.clone();
                                    bind(read_closure_body(parse_capb.clone(), ret.clone(),
                                        more.clone()), ({
                                          let ret_cap = ret.clone();
                                          let args_capa = args_cap.clone();
                                          Rc::new(move |ab: (Expr, List<Lexeme>)| -> Option<(Expr,
                                            List<Lexeme>)> {
                                            {
                                            let (body, rest) = ab.clone();
                                            Option::Some((expr_node(Ekind::EClosure(moved_capb, args_capa.clone(),
                                            ret_cap.clone(), Box::new(body.clone()))), rest.clone()))
                                            }
                                            })
                                        }) as Rc<dyn Fn((Expr, List<Lexeme>)) -> Option<(Expr,
                                        List<Lexeme>)>>)
                                  }
                                })
                            }) as Rc<dyn Fn((Option<Ty>, List<Lexeme>)) -> Option<(Expr,
                            List<Lexeme>)>>)
                      })
                            })
                                as Rc<
                                    dyn Fn(List<(Pat, Option<Ty>)>) -> Option<(Expr, List<Lexeme>)>,
                                >,
                        )
                    }
                },
            )
        }) as Rc<dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<(Expr, List<Lexeme>)>>,
    )
}

pub fn parse_panic(args: List<Lexeme>) -> Option<Ekind> {
    match (crate::Bytes::uncons(args.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => {
            Option::Some(Ekind::EPanic(Option::<MacroStringLiteral>::None))
        }
        Option::Some((Lexeme::Atom(LexKind::NameTok, _), _)) => Option::<Ekind>::None,
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, word), ys)) => {
            match (crate::Bytes::uncons(ys.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => match (read_literal_text(word.clone())) {
                    Option::<Lit>::None => Option::<Ekind>::None,
                    Option::Some(Lit::LUnit) => Option::<Ekind>::None,
                    Option::Some(Lit::LBool(_)) => Option::<Ekind>::None,
                    Option::Some(Lit::LInt(_, _)) => Option::<Ekind>::None,
                    Option::Some(Lit::LChar(_)) => Option::<Ekind>::None,
                    Option::Some(Lit::LByte(_)) => Option::<Ekind>::None,
                    Option::Some(Lit::LStr(bytes)) => Option::Some(Ekind::EPanic(Option::Some(
                        MacroStringLiteral::MacroStringLiteral(
                            source_bytes(word.clone()),
                            bytes.clone(),
                        ),
                    ))),
                    Option::Some(Lit::LByteStr(_)) => Option::<Ekind>::None,
                    _ => panic!("non-exhaustive match"),
                },
                Option::Some((_, _)) => Option::<Ekind>::None,
                _ => panic!("non-exhaustive match"),
            }
        }
        Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => Option::<Ekind>::None,
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => Option::<Ekind>::None,
        Option::Some((Lexeme::Group(_, _), _)) => Option::<Ekind>::None,
        _ => panic!("non-exhaustive match"),
    }
}

pub fn field_expr(
    tab: Symtab,
    parser: Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
    ts: List<Lexeme>,
) -> Option<((u64, Expr), List<Lexeme>)> {
    crate::runtime::Option::bind_borrowed(
        &take_name(tab.clone(), ts.clone()),
        ({
            Rc::new(
                move |a: (u64, List<Lexeme>)| -> Option<((u64, Expr), List<Lexeme>)> {
                    {
                        let (name, rest) = a.clone();
                        if (ty_starts(
                            ty_sym(identity::<List<u8>>(List::literal(b":"))),
                            rest.clone(),
                        )) {
                            crate::runtime::Option::map_option_borrowed(
                                ({
                                    Rc::new(move |aa: (Expr, List<Lexeme>)| -> ((u64, Expr),
                          List<Lexeme>) {
                          apfst(({
                                Rc::new(move |ab: Expr| -> (u64, Expr) {
                                    (name, ab.clone())
                                  })
                              }) as Rc<dyn Fn(Expr) -> (u64, Expr)>, aa.clone())
                        })
                                })
                                    as Rc<
                                        dyn Fn((Expr, List<Lexeme>)) -> ((u64, Expr), List<Lexeme>),
                                    >,
                                &(*parser)(tl(rest.clone())),
                            )
                        } else {
                            Option::Some((
                                (name, expr_node(Ekind::EVar(Ident::Raw(name)))),
                                rest.clone(),
                            ))
                        }
                    }
                },
            )
        }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<((u64, Expr), List<Lexeme>)>>,
    )
}

pub fn read_arms(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<List<Arm>> {
    if (fuel.clone() == BigInt::ZERO) {
        if (null(ts.clone())) {
            Option::Some(identity::<List<Arm>>(List::nil()))
        } else {
            Option::<List<Arm>>::None
        }
    } else {
        if (null(ts.clone())) {
            Option::Some(identity::<List<Arm>>(List::nil()))
        } else {
            {
                let (head, after) = split_plain(
                    ty_sym(identity::<List<u8>>(List::literal(b"=>"))),
                    ts.clone(),
                );
                crate::runtime::Option::bind_borrowed(
                    &after_token(
                        ty_sym(identity::<List<u8>>(List::literal(b"=>"))),
                        after.clone(),
                    ),
                    ({
                        let fuel_cap = fuel;
                        let tab_cap = tab.clone();
                        let ts_cap = ts.clone();
                        let head_cap = head.clone();
                        Rc::new(move |rhs: List<Lexeme>| -> Option<List<Arm>> {
                            {
                                let (lhs, guard) = split_plain(
                                    token_name(identity::<List<u8>>(List::literal(b"if"))),
                                    head_cap.clone(),
                                );
                                bind(
                                    read_pattern(
                                        ty_fuel(ts_cap.clone()),
                                        tab_cap.clone(),
                                        if (ty_starts(
                                            ty_sym(identity::<List<u8>>(List::literal(b"|"))),
                                            lhs.clone(),
                                        )) {
                                            tl(lhs.clone())
                                        } else {
                                            lhs.clone()
                                        },
                                    ),
                                    ({
                                        let rhs_cap = rhs.clone();
                                        let tab_capa = tab_cap.clone();
                                        let fuel_capa = fuel_cap.clone();
                                        let guard_cap = guard.clone();
                                        Rc::new(move |p: Pat| -> Option<List<Arm>> {
                                            bind(
                                                if (null(guard_cap.clone())) {
                                                    Option::Some(Option::<Expr>::None)
                                                } else {
                                                    crate::runtime::Option::map_option_borrowed(
                                                        Rc::new(move |a: Expr| -> Option<Expr> {
                                                            Option::Some(a.clone())
                                                        })
                                                            as Rc<dyn Fn(Expr) -> Option<Expr>>,
                                                        &whole(
                                                            ({
                                                                let tab_capb = tab_capa.clone();
                                                                let fuel_capb = fuel_capa.clone();
                                                                Rc::new(move |a: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                                            read_expr(match ((fuel_capb.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capb.clone(), true, BigInt::ZERO, a.clone())
                                            })
                                                            })
                                                                as Rc<
                                                                    dyn Fn(
                                                                        List<Lexeme>,
                                                                    )
                                                                        -> Option<(
                                                                        Expr,
                                                                        List<Lexeme>,
                                                                    )>,
                                                                >,
                                                            tl(guard_cap.clone()),
                                                        ),
                                                    )
                                                },
                                                ({
                                                    let p_cap = p.clone();
                                                    let rhs_capa = rhs_cap.clone();
                                                    let tab_capb = tab_capa.clone();
                                                    let fuel_capb = fuel_capa.clone();
                                                    Rc::new(move |g: Option<Expr>| -> Option<List<Arm>> {
                                        bind(read_statement_expr(({
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            Rc::new(move |a: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                                            read_prefix(match ((fuel_capc.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capc.clone(), true, a.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
                                            ({
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            Rc::new(move |a: Expr, b: List<Lexeme>| -> Option<(Expr,
                                            List<Lexeme>)> {
                                            crate::parser::read_suffix_borrowed(match ((fuel_capc.clone(),
                                            <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capc.clone(), true, &BigInt::ZERO, a.clone(),
                                            b.clone())
                                            })
                                            }) as Rc<dyn Fn(Expr, List<Lexeme>) -> Option<(Expr,
                                            List<Lexeme>)>>, rhs_capa.clone()), ({
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            let g_cap = g.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |a: (Expr, List<Lexeme>)| -> Option<List<Arm>> {
                                            {
                                            let (e, tail) = a.clone();
                                            bind(if (null(tail.clone())) {
                                            Option::Some(identity::<List<Lexeme>>(List::nil()))
                                            } else {
                                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b","))),
                                            tail.clone())) {
                                            Option::Some(tl(tail.clone()))
                                            } else {
                                            if (block_expression(e.clone())) {
                                            Option::Some(tail.clone())
                                            } else {
                                            Option::<List<Lexeme>>::None
                                            }
                                            }
                                            }, ({
                                            let tab_capd = tab_capc.clone();
                                            let fuel_capd = fuel_capc.clone();
                                            let e_cap = e.clone();
                                            let g_capa = g_cap.clone();
                                            let p_capb = p_capa.clone();
                                            Rc::new(move |more: List<Lexeme>| -> Option<List<Arm>> {
                                            crate::runtime::Option::map_option_borrowed(({
                                            let e_capa = e_cap.clone();
                                            let g_capb = g_capa.clone();
                                            let p_capc = p_capb.clone();
                                            Rc::new(move |aa: List<Arm>| -> List<Arm> {
                                            identity::<List<Arm>>(List::cons(Arm::Arm(p_capc.clone(),
                                            Box::new(g_capb.clone()), Box::new(e_capa.clone())),
                                            aa.clone()))
                                            })
                                            }) as Rc<dyn Fn(List<Arm>) -> List<Arm>>, &read_arms(match ((fuel_capd.clone(),
                                            <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capd.clone(), more.clone()))
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<List<Arm>>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((Expr, List<Lexeme>)) -> Option<List<Arm>>>)
                                      })
                                                })
                                                    as Rc<
                                                        dyn Fn(Option<Expr>) -> Option<List<Arm>>,
                                                    >,
                                            )
                                        })
                                    })
                                        as Rc<dyn Fn(Pat) -> Option<List<Arm>>>,
                                )
                            }
                        })
                    }) as Rc<dyn Fn(List<Lexeme>) -> Option<List<Arm>>>,
                )
            }
        }
    }
}

pub fn read_prefix(
    fuel: BigInt,
    tab: Symtab,
    records: bool,
    ts: List<Lexeme>,
) -> Option<(Expr, List<Lexeme>)> {
    if (fuel.clone() == BigInt::ZERO) {
        Option::<(Expr, List<Lexeme>)>::None
    } else {
        {
            let expression = ({
                let tab_cap = tab.clone();
                let fuel_cap = fuel.clone();
                Rc::new(move |a: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                    read_expr(
                        match ((fuel_cap.clone(), <BigInt as One>::one().clone())) {
                            (m, n) => {
                                if (m <= n) {
                                    BigInt::ZERO
                                } else {
                                    m - n
                                }
                            }
                        },
                        tab_cap.clone(),
                        true,
                        BigInt::ZERO,
                        a.clone(),
                    )
                })
            })
                as Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>;
            let condition = ({
                let tab_cap = tab.clone();
                let fuel_cap = fuel.clone();
                Rc::new(move |a: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                    read_expr(
                        match ((fuel_cap.clone(), <BigInt as One>::one().clone())) {
                            (m, n) => {
                                if (m <= n) {
                                    BigInt::ZERO
                                } else {
                                    m - n
                                }
                            }
                        },
                        tab_cap.clone(),
                        false,
                        BigInt::ZERO,
                        a.clone(),
                    )
                })
            })
                as Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>;
            let args = ({
                let expression_cap = expression.clone();
                Rc::new(move |body: List<Lexeme>| -> Option<List<Expr>> {
                    whole(
                        ({
                            let expression_capa = expression_cap.clone();
                            let body_cap = body.clone();
                            Rc::new(
                                move |a: List<Lexeme>| -> Option<(List<Expr>, List<Lexeme>)> {
                                    delimited_list(
                                        suc(size_list(body_cap.clone())),
                                        expression_capa.clone(),
                                        a.clone(),
                                    )
                                },
                            )
                        })
                            as Rc<dyn Fn(List<Lexeme>) -> Option<(List<Expr>, List<Lexeme>)>>,
                        body.clone(),
                    )
                })
            }) as Rc<dyn Fn(List<Lexeme>) -> Option<List<Expr>>>;
            let block = ({
                let tab_cap = tab.clone();
                let fuel_cap = fuel.clone();
                Rc::new(move |a: List<Lexeme>| -> Option<Blk> {
                    read_rust_block(
                        match ((fuel_cap.clone(), <BigInt as One>::one().clone())) {
                            (m, n) => {
                                if (m <= n) {
                                    BigInt::ZERO
                                } else {
                                    m - n
                                }
                            }
                        },
                        tab_cap.clone(),
                        a.clone(),
                    )
                })
            }) as Rc<dyn Fn(List<Lexeme>) -> Option<Blk>>;
            let path_value = ({
                let expression_cap = expression.clone();
                let records_cap = records;
                let ts_cap = ts.clone();
                let tab_cap = tab.clone();
                Rc::new(
                    move |tokens: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                        bind(
                            read_path(tab_cap.clone(), tokens.clone()),
                            ({
                                let expression_capa = expression_cap.clone();
                                let records_capa = records_cap;
                                let tab_capa = tab_cap.clone();
                                let ts_capa = ts_cap.clone();
                                Rc::new(move |a: (List<u64>, List<Lexeme>)| -> Option<(Expr,
                        List<Lexeme>)> {
                        {
                          let (p, more) = a.clone();
                          bind(generic_args(ty_fuel(ts_capa.clone()), tab_capa.clone(),
                              more.clone()), ({
                                let expression_capb = expression_capa.clone();
                                let records_capb = records_capa;
                                let tab_capb = tab_capa.clone();
                                let p_cap = p.clone();
                                Rc::new(move |aa: (List<Ty>, List<Lexeme>)| -> Option<(Expr,
                                    List<Lexeme>)> {
                                    {
                                      let (tys, rest) = aa.clone();
                                      if (!null(tys.clone()) && ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          rest.clone())) {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let tys_cap = tys.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |ab: (u64, List<Lexeme>)| -> (Expr, List<Lexeme>) {
                                            {
                                            let (n, ac) = ab.clone();
                                            (expr_node(Ekind::EAssocPath(PathRef::PathRef(p_capa.clone(),
                                            Option::<List<u64>>::None), tys_cap.clone(), n)), ac.clone())
                                            }
                                            })
                                            }) as Rc<dyn Fn((u64, List<Lexeme>)) -> (Expr, List<Lexeme>)>,
                                          &take_name(tab_capb.clone(), tl(rest.clone())))
                                      } else {
                                        match (crate::Bytes::uncons(rest.clone())) {
                                          Option::<(Lexeme, List<Lexeme>)>::None => Option::Some((crate::parser::make_path_expr_borrowed(
                                            &tab_capb.clone(), p_cap.clone(), tys.clone()), rest.clone())),
                                          Option::Some((Lexeme::Atom(_, _), _)) => Option::Some((crate::parser::make_path_expr_borrowed(
                                            &tab_capb.clone(), p_cap.clone(), tys.clone()), rest.clone())),
                                          Option::Some((Lexeme::Group(Delim::Round, _), _)) => Option::Some((crate::parser::make_path_expr_borrowed(
                                            &tab_capb.clone(), p_cap.clone(), tys.clone()), rest.clone())),
                                          Option::Some((Lexeme::Group(Delim::Square, _), _)) => Option::Some((crate::parser::make_path_expr_borrowed(
                                            &tab_capb.clone(), p_cap.clone(), tys.clone()), rest.clone())),
                                          Option::Some((Lexeme::Group(Delim::Curly, p0), ys)) => {
                                            let fields = *p0;
                                            if (records_capb) {
                                            crate::runtime::Option::map_option_borrowed(({
                                            let ys_cap = ys.clone();
                                            let tys_cap = tys.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |fs: List<(u64, Expr)>| -> (Expr, List<Lexeme>) {
                                            (expr_node(Ekind::EStruct(PathRef::PathRef(p_capa.clone(),
                                            Option::<List<u64>>::None), tys_cap.clone(), Box::new(fs.clone()))),
                                            ys_cap.clone())
                                            })
                                            }) as Rc<dyn Fn(List<(u64, Expr)>) -> (Expr, List<Lexeme>)>,
                                            &whole(({
                                            let expression_capc = expression_capb.clone();
                                            let tab_capc = tab_capb.clone();
                                            let fields_cap = fields.clone();
                                            Rc::new(move |ab: List<Lexeme>| -> Option<(List<(u64,
                                            Expr)>, List<Lexeme>)> {
                                            delimited_list(suc(size_list(fields_cap.clone())), ({
                                            let expression_capd = expression_capc.clone();
                                            let tab_capd = tab_capc.clone();
                                            Rc::new(move |ac: List<Lexeme>| -> Option<((u64, Expr),
                                            List<Lexeme>)> {
                                            field_expr(tab_capd.clone(), expression_capd.clone(),
                                            ac.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<((u64, Expr),
                                            List<Lexeme>)>>, ab.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(List<(u64, Expr)>,
                                            List<Lexeme>)>>, fields.clone()))
                                            } else {
                                            Option::Some((crate::parser::make_path_expr_borrowed(&tab_capb.clone(),
                                            p_cap.clone(), tys.clone()), rest.clone()))
                                            }
                                          }, _ => panic!("non-exhaustive match")
                                        }
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<(Expr,
                              List<Lexeme>)>>)
                        }
                      })
                            })
                                as Rc<
                                    dyn Fn(
                                        (List<u64>, List<Lexeme>),
                                    )
                                        -> Option<(Expr, List<Lexeme>)>,
                                >,
                        )
                    },
                )
            })
                as Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>;
            match (crate::Bytes::uncons(ts.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => Option::<(Expr, List<Lexeme>)>::None,
                Option::Some((y, ys)) => {
                    match (read_lit(y.clone())) {
                        Option::<Lit>::None => {
                            match (y.clone()) {
                                Lexeme::Atom(LexKind::NameTok, s) => {
                                    if (crate::Bytes::text_equal(
                                        s.clone(),
                                        identity::<List<u8>>(List::literal(b"if")),
                                    )) {
                                        bind(
                                            read_if_condition(
                                                ty_fuel(ts.clone()),
                                                tab.clone(),
                                                condition.clone(),
                                                ({
                                                    let tab_cap = tab.clone();
                                                    let fuel_cap = fuel.clone();
                                                    Rc::new(move |a: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                          read_expr(match ((fuel_cap.clone(), <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab_cap.clone(), false, suc(crate::runtime::Product_Type::snd_borrowed(&crate::printer::write_operator_borrowed(
                                  &Bop::OpAnd))), a.clone())
                        })
                                                })
                                                    as Rc<
                                                        dyn Fn(
                                                            List<Lexeme>,
                                                        )
                                                            -> Option<(Expr, List<Lexeme>)>,
                                                    >,
                                                ys.clone(),
                                            ),
                                            ({
                                                let tab_cap = tab.clone();
                                                let fuel_cap = fuel;
                                                let block_cap = block.clone();
                                                Rc::new(move |a: (Rc<dyn Fn(Blk, Option<Expr>) -> Ekind>,
                        List<Lexeme>)| -> Option<(Expr, List<Lexeme>)> {
                        {
                          let (branch, more) = a.clone();
                          crate::runtime::Option::bind_borrowed(&take_block(more.clone()),
                            ({
                                let branch_cap = branch.clone();
                                let tab_capa = tab_cap.clone();
                                let fuel_capa = fuel_cap.clone();
                                let block_capa = block_cap.clone();
                                Rc::new(move |aa: (List<Lexeme>, List<Lexeme>)| -> Option<(Expr,
                                    List<Lexeme>)> {
                                    {
                                      let (body, after) = aa.clone();
                                      crate::runtime::Option::bind_borrowed(&(*block_capa)(body.clone()),
                                        ({
                                            let branch_capa = branch_cap.clone();
                                            let after_cap = after.clone();
                                            let tab_capb = tab_capa.clone();
                                            let fuel_capb = fuel_capa.clone();
                                            Rc::new(move |yes: Blk| -> Option<(Expr, List<Lexeme>)> {
                                            crate::runtime::Option::bind_borrowed(&read_if_else(match ((fuel_capb.clone(),
                                            <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capb.clone(), after_cap.clone()), ({
                                            let yes_cap = yes.clone();
                                            let branch_capb = branch_capa.clone();
                                            Rc::new(move |ab: (Option<Expr>, List<Lexeme>)| -> Option<(Expr,
                                            List<Lexeme>)> {
                                            {
                                            let (alt, enda) = ab.clone();
                                            Option::Some((expr_node((*branch_capb)(yes_cap.clone(),
                                            alt.clone())), enda.clone()))
                                            }
                                            })
                                            }) as Rc<dyn Fn((Option<Expr>, List<Lexeme>)) -> Option<(Expr,
                                            List<Lexeme>)>>)
                                            })
                                          }) as Rc<dyn Fn(Blk) -> Option<(Expr, List<Lexeme>)>>)
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<(Expr,
                              List<Lexeme>)>>)
                        }
                      })
                                            })
                                                as Rc<
                                                    dyn Fn(
                                                        (
                                                            Rc<dyn Fn(Blk, Option<Expr>) -> Ekind>,
                                                            List<Lexeme>,
                                                        ),
                                                    )
                                                        -> Option<(Expr, List<Lexeme>)>,
                                                >,
                                        )
                                    } else {
                                        if (crate::Bytes::text_equal(
                                            s.clone(),
                                            identity::<List<u8>>(List::literal(b"match")),
                                        )) {
                                            crate::runtime::Option::bind_borrowed(
                                                &(*condition)(ys.clone()),
                                                ({
                                                    let tab_cap = tab.clone();
                                                    Rc::new(move |a: (Expr, List<Lexeme>)| -> Option<(Expr,
                          List<Lexeme>)> {
                          {
                            let (e, more) = a.clone();
                            crate::runtime::Option::bind_borrowed(&take_block(more.clone()),
                              ({
                                  let e_cap = e.clone();
                                  let tab_capa = tab_cap.clone();
                                  let fuel_capa = fuel.clone();
                                  Rc::new(move |aa: (List<Lexeme>, List<Lexeme>)| -> Option<(Expr,
                                      List<Lexeme>)> {
                                      {
                                        let (body, after) = aa.clone();
                                        crate::runtime::Option::bind_borrowed(&read_arms(match ((fuel_capa.clone(),
                                            <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capa.clone(), body.clone()), ({
                                            let after_cap = after.clone();
                                            let e_capa = e_cap.clone();
                                            Rc::new(move |arms: List<Arm>| -> Option<(Expr, List<Lexeme>)> {
                                            Option::Some((expr_node(Ekind::EMatch(Box::new(e_capa.clone()),
                                            Box::new(arms.clone()))), after_cap.clone()))
                                            })
                                            }) as Rc<dyn Fn(List<Arm>) -> Option<(Expr, List<Lexeme>)>>)
                                      }
                                    })
                                }) as Rc<dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<(Expr,
                                List<Lexeme>)>>)
                          }
                        })
                                                })
                                                    as Rc<
                                                        dyn Fn(
                                                            (Expr, List<Lexeme>),
                                                        )
                                                            -> Option<(Expr, List<Lexeme>)>,
                                                    >,
                                            )
                                        } else {
                                            if (crate::Bytes::text_equal(
                                                s.clone(),
                                                identity::<List<u8>>(List::literal(b"while")),
                                            )) {
                                                crate::runtime::Option::bind_borrowed(
                                                    &(*condition)(ys.clone()),
                                                    ({
                                                        let block_cap = block.clone();
                                                        Rc::new(move |a: (Expr, List<Lexeme>)| -> Option<(Expr,
                            List<Lexeme>)> {
                            {
                              let (c, more) = a.clone();
                              crate::runtime::Option::bind_borrowed(&take_block(more.clone()),
                                ({
                                    let c_cap = c.clone();
                                    let block_capa = block_cap.clone();
                                    Rc::new(move |aa: (List<Lexeme>, List<Lexeme>)| -> Option<(Expr,
                                        List<Lexeme>)> {
                                        {
                                          let (body, after) = aa.clone();
                                          crate::runtime::Option::bind_borrowed(&(*block_capa)(body.clone()),
                                            ({
                                            let after_cap = after.clone();
                                            let c_capa = c_cap.clone();
                                            Rc::new(move |b: Blk| -> Option<(Expr, List<Lexeme>)> {
                                            Option::Some((expr_node(Ekind::EWhile(Box::new(c_capa.clone()),
                                            Box::new(b.clone()))), after_cap.clone()))
                                            })
                                            }) as Rc<dyn Fn(Blk) -> Option<(Expr, List<Lexeme>)>>)
                                        }
                                      })
                                  }) as Rc<dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<(Expr,
                                  List<Lexeme>)>>)
                            }
                          })
                                                    })
                                                        as Rc<
                                                            dyn Fn(
                                                                (Expr, List<Lexeme>),
                                                            )
                                                                -> Option<(Expr, List<Lexeme>)>,
                                                        >,
                                                )
                                            } else {
                                                if (crate::Bytes::text_equal(
                                                    s.clone(),
                                                    identity::<List<u8>>(List::literal(b"loop")),
                                                )) {
                                                    crate::runtime::Option::bind_borrowed(
                                                        &take_block(ys.clone()),
                                                        ({
                                                            let block_cap = block.clone();
                                                            Rc::new(move |a: (List<Lexeme>, List<Lexeme>)| -> Option<(Expr,
                              List<Lexeme>)> {
                              {
                                let (body, after) = a.clone();
                                crate::runtime::Option::bind_borrowed(&(*block_cap)(body.clone()),
                                  ({
                                      let after_cap = after.clone();
                                      Rc::new(move |b: Blk| -> Option<(Expr, List<Lexeme>)> {
                                          Option::Some((expr_node(Ekind::ELoop(Box::new(b.clone()))),
                                            after_cap.clone()))
                                        })
                                    }) as Rc<dyn Fn(Blk) -> Option<(Expr, List<Lexeme>)>>)
                              }
                            })
                                                        })
                                                            as Rc<
                                                                dyn Fn(
                                                                    (List<Lexeme>, List<Lexeme>),
                                                                )
                                                                    -> Option<(
                                                                    Expr,
                                                                    List<Lexeme>,
                                                                )>,
                                                            >,
                                                    )
                                                } else {
                                                    if (crate::Bytes::text_equal(
                                                        s.clone(),
                                                        identity::<List<u8>>(List::literal(
                                                            b"move",
                                                        )),
                                                    )) {
                                                        read_closure(
                                                            ty_fuel(ts.clone()),
                                                            tab.clone(),
                                                            expression,
                                                            true,
                                                            ys.clone(),
                                                        )
                                                    } else {
                                                        if (crate::Bytes::text_equal(
                                                            s.clone(),
                                                            identity::<List<u8>>(List::literal(
                                                                b"panic",
                                                            )),
                                                        ) && ty_starts(
                                                            ty_sym(identity::<List<u8>>(
                                                                List::literal(b"!"),
                                                            )),
                                                            ys.clone(),
                                                        )) {
                                                            match (crate::Bytes::uncons(tl(ys.clone()))) {
                          Option::<(Lexeme, List<Lexeme>)>::None => Option::<(Expr,
                            List<Lexeme>)>::None, Option::Some((Lexeme::Atom(_, _),
                              _)) => Option::<(Expr, List<Lexeme>)>::None, Option::Some((Lexeme::Group(Delim::Round,
                                p0), ysa)) => {
                            let inner = *p0;
                            crate::runtime::Option::map_option_borrowed(({
                                  let ys_cap = ysa.clone();
                                  Rc::new(move |k: Ekind| -> (Expr, List<Lexeme>) {
                                      (expr_node(k.clone()), ys_cap.clone())
                                    })
                                }) as Rc<dyn Fn(Ekind) -> (Expr, List<Lexeme>)>, &parse_panic(inner.clone()))
                          }, Option::Some((Lexeme::Group(Delim::Square, _), _)) => Option::<(Expr,
                            List<Lexeme>)>::None, Option::Some((Lexeme::Group(Delim::Curly,
                                _), _)) => Option::<(Expr, List<Lexeme>)>::None, _ => panic!("non-exhaustive match")
                        }
                                                        } else {
                                                            (*path_value)(ts.clone())
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                Lexeme::Atom(LexKind::LiteralTok, _) => {
                                    Option::<(Expr, List<Lexeme>)>::None
                                }
                                Lexeme::Atom(LexKind::PunctTok, s) => {
                                    if (crate::Bytes::text_equal(
                                        s.clone(),
                                        identity::<List<u8>>(List::literal(b"|")),
                                    ) || crate::Bytes::text_equal(
                                        s.clone(),
                                        identity::<List<u8>>(List::literal(b"||")),
                                    )) {
                                        read_closure(
                                            ty_fuel(ts.clone()),
                                            tab.clone(),
                                            expression,
                                            false,
                                            ts.clone(),
                                        )
                                    } else {
                                        if (crate::Bytes::text_equal(
                                            s.clone(),
                                            identity::<List<u8>>(List::literal(b"<")),
                                        ) || crate::Bytes::text_equal(
                                            s.clone(),
                                            identity::<List<u8>>(List::literal(b"<<")),
                                        )) {
                                            read_trait_call(
                                                ty_fuel(ts.clone()),
                                                tab.clone(),
                                                ({
                                                    let expression_cap = expression;
                                                    let ts_cap = ts.clone();
                                                    Rc::new(move |a: List<Lexeme>| -> Option<(List<Expr>,
                          List<Lexeme>)> {
                          delimited_list(ty_fuel(ts_cap.clone()), expression_cap.clone(),
                            a.clone())
                        })
                                                })
                                                    as Rc<
                                                        dyn Fn(
                                                            List<Lexeme>,
                                                        )
                                                            -> Option<(
                                                            List<Expr>,
                                                            List<Lexeme>,
                                                        )>,
                                                    >,
                                                ts.clone(),
                                            )
                                        } else {
                                            match (map_of(
                                                identity::<List<(List<u8>, Uop)>>(List::cons(
                                                    (
                                                        identity::<List<u8>>(List::literal(b"-")),
                                                        Uop::OpNeg,
                                                    ),
                                                    identity::<List<(List<u8>, Uop)>>(List::cons(
                                                        (
                                                            identity::<List<u8>>(List::literal(
                                                                b"!",
                                                            )),
                                                            Uop::OpNot,
                                                        ),
                                                        identity::<List<(List<u8>, Uop)>>(
                                                            List::cons(
                                                                (
                                                                    identity::<List<u8>>(
                                                                        List::literal(b"*"),
                                                                    ),
                                                                    Uop::OpDeref,
                                                                ),
                                                                identity::<List<(List<u8>, Uop)>>(
                                                                    List::nil(),
                                                                ),
                                                            ),
                                                        ),
                                                    )),
                                                )),
                                                s.clone(),
                                            )) {
                                                Option::<Uop>::None => {
                                                    if (crate::Bytes::text_equal(
                                                        s.clone(),
                                                        identity::<List<u8>>(List::literal(b"&")),
                                                    )) {
                                                        {
                                                            let (m, more) = take_mut(ys.clone());
                                                            crate::runtime::Option::map_option_borrowed(({
                            Rc::new(move |a: (Expr, List<Lexeme>)| -> (Expr, List<Lexeme>) {
                                apfst(({
                                      let m_capa = m.clone();
                                      Rc::new(move |aa: Expr| -> Expr {
                                          (*comp(Rc::new(move |ab: Ekind| -> Expr {
                                            expr_node(ab.clone())
                                            }) as Rc<dyn Fn(Ekind) -> Expr>, ({
                                            let m_capb = m_capa.clone();
                                            Rc::new(move |ab: Expr| -> Ekind {
                                            Ekind::EBorrow(m_capb.clone(), Box::new(ab.clone()))
                                            })
                                            }) as Rc<dyn Fn(Expr) -> Ekind>))(aa.clone())
                                        })
                                    }) as Rc<dyn Fn(Expr) -> Expr>, a.clone())
                              })
                          }) as Rc<dyn Fn((Expr, List<Lexeme>)) -> (Expr, List<Lexeme>)>,
                        &read_expr(match ((fuel, <BigInt as One>::one().clone())) {
                            (m, n) => if (m <= n) {
                              BigInt::ZERO
                            } else {
                              m - n
                            }
                          }, tab.clone(), records, unary_precedence(), more.clone()))
                                                        }
                                                    } else {
                                                        if (crate::Bytes::text_equal(
                                                            s.clone(),
                                                            identity::<List<u8>>(List::literal(
                                                                b"::",
                                                            )),
                                                        )) {
                                                            (*path_value)(ts.clone())
                                                        } else {
                                                            Option::<(Expr, List<Lexeme>)>::None
                                                        }
                                                    }
                                                }
                                                Option::Some(u) => {
                                                    crate::runtime::Option::map_option_borrowed(
                                                        ({
                                                            let u_cap = u.clone();
                                                            Rc::new(move |a: (Expr, List<Lexeme>)| -> (Expr, List<Lexeme>) {
                            apfst(({
                                  let u_capa = u_cap.clone();
                                  Rc::new(move |aa: Expr| -> Expr {
                                      (*comp(Rc::new(move |ab: Ekind| -> Expr {
                                            expr_node(ab.clone())
                                            }) as Rc<dyn Fn(Ekind) -> Expr>, ({
                                            let u_capb = u_capa.clone();
                                            Rc::new(move |ab: Expr| -> Ekind {
                                            Ekind::EUnOp(u_capb.clone(), Box::new(ab.clone()))
                                            })
                                            }) as Rc<dyn Fn(Expr) -> Ekind>))(aa.clone())
                                    })
                                }) as Rc<dyn Fn(Expr) -> Expr>, a.clone())
                          })
                                                        })
                                                            as Rc<
                                                                dyn Fn(
                                                                    (Expr, List<Lexeme>),
                                                                )
                                                                    -> (Expr, List<Lexeme>),
                                                            >,
                                                        &read_expr(
                                                            match ((
                                                                fuel,
                                                                <BigInt as One>::one().clone(),
                                                            )) {
                                                                (m, n) => {
                                                                    if (m <= n) {
                                                                        BigInt::ZERO
                                                                    } else {
                                                                        m - n
                                                                    }
                                                                }
                                                            },
                                                            tab.clone(),
                                                            records,
                                                            unary_precedence(),
                                                            ys.clone(),
                                                        ),
                                                    )
                                                }
                                                _ => panic!("non-exhaustive match"),
                                            }
                                        }
                                    }
                                }
                                Lexeme::Atom(LexKind::CommentTok, _) => {
                                    Option::<(Expr, List<Lexeme>)>::None
                                }
                                Lexeme::Group(Delim::Round, p0) => {
                                    let inner = *p0;
                                    bind(
                                        (*args)(inner.clone()),
                                        ({
                                            let ys_cap = ys.clone();
                                            let inner_cap = inner.clone();
                                            Rc::new(move |es: List<Expr>| -> Option<(Expr, List<Lexeme>)> {
                        {
                          let tuple = !null(inner_cap.clone()) && <Lexeme as Equal>::equal(last(inner_cap.clone()),
                            ty_sym(identity::<List<u8>>(List::literal(b","))));
                          match (crate::Bytes::uncons(es.clone())) {
                            Option::<(Expr, List<Expr>)>::None => Option::Some((expr_node(Ekind::ETuple(Box::new(es.clone()))),
                                ys_cap.clone())), Option::Some((ya, ysa)) => match (crate::Bytes::uncons(ysa.clone())) {
                              Option::<(Expr, List<Expr>)>::None => Option::Some((if (tuple) {
                                    expr_node(Ekind::ETuple(Box::new(identity::<List<Expr>>(List::cons(ya.clone(),
                                            identity::<List<Expr>>(List::nil()))))))
                                  } else {
                                    ya.clone()
                                  }, ys_cap.clone())), Option::Some((_, _)) => Option::Some((expr_node(Ekind::ETuple(Box::new(
                                        es.clone()))), ys_cap.clone())), _ => panic!("non-exhaustive match")
                            }, _ => panic!("non-exhaustive match")
                          }
                        }
                      })
                                        })
                                            as Rc<
                                                dyn Fn(List<Expr>) -> Option<(Expr, List<Lexeme>)>,
                                            >,
                                    )
                                }
                                Lexeme::Group(Delim::Square, p0) => {
                                    let inner = *p0;
                                    crate::runtime::Option::map_option_borrowed(
                                        ({
                                            let ys_cap = ys.clone();
                                            Rc::new(move |es: List<Expr>| -> (Expr, List<Lexeme>) {
                                                (
                                                    expr_node(Ekind::EArray(Box::new(es.clone()))),
                                                    ys_cap.clone(),
                                                )
                                            })
                                        })
                                            as Rc<dyn Fn(List<Expr>) -> (Expr, List<Lexeme>)>,
                                        &(*args)(inner.clone()),
                                    )
                                }
                                Lexeme::Group(Delim::Curly, p0) => {
                                    let inner = *p0;
                                    crate::runtime::Option::map_option_borrowed(
                                        ({
                                            let ys_cap = ys.clone();
                                            Rc::new(move |b: Blk| -> (Expr, List<Lexeme>) {
                                                (
                                                    expr_node(Ekind::EBlock(Box::new(b))),
                                                    ys_cap.clone(),
                                                )
                                            })
                                        })
                                            as Rc<dyn Fn(Blk) -> (Expr, List<Lexeme>)>,
                                        &(*block)(inner.clone()),
                                    )
                                }
                            }
                        }
                        Option::Some(l) => {
                            Option::Some((expr_node(Ekind::ELit(l.clone())), ys.clone()))
                        }
                        _ => panic!("non-exhaustive match"),
                    }
                }
                _ => panic!("non-exhaustive match"),
            }
        }
    }
}

pub fn read_expr(
    fuel: BigInt,
    tab: Symtab,
    records: bool,
    context_prec: BigInt,
    ts: List<Lexeme>,
) -> Option<(Expr, List<Lexeme>)> {
    if (fuel.clone() == BigInt::ZERO) {
        Option::<(Expr, List<Lexeme>)>::None
    } else {
        bind(
            read_prefix(
                match ((fuel.clone(), <BigInt as One>::one().clone())) {
                    (m, n) => {
                        if (m <= n) {
                            BigInt::ZERO
                        } else {
                            m - n
                        }
                    }
                },
                tab.clone(),
                records,
                ts.clone(),
            ),
            ({
                let context_prec_cap = context_prec;
                let records_cap = records;
                let tab_cap = tab.clone();
                Rc::new(
                    move |a: (Expr, List<Lexeme>)| -> Option<(Expr, List<Lexeme>)> {
                        {
                            let (aa, b) = a.clone();
                            crate::parser::read_suffix_borrowed(
                                match ((fuel.clone(), <BigInt as One>::one().clone())) {
                                    (m, n) => {
                                        if (m <= n) {
                                            BigInt::ZERO
                                        } else {
                                            m - n
                                        }
                                    }
                                },
                                tab_cap.clone(),
                                records_cap,
                                &context_prec_cap,
                                aa.clone(),
                                b.clone(),
                            )
                        }
                    },
                )
            }) as Rc<dyn Fn((Expr, List<Lexeme>)) -> Option<(Expr, List<Lexeme>)>>,
        )
    }
}

pub fn read_suffix(
    fuel: BigInt,
    tab: Symtab,
    records: bool,
    context_prec: BigInt,
    lhs: Expr,
    ts: List<Lexeme>,
) -> Option<(Expr, List<Lexeme>)> {
    crate::parser::read_suffix_borrowed(fuel, tab, records, &context_prec, lhs, ts)
}

pub(crate) fn read_suffix_borrowed(
    fuel: BigInt,
    tab: Symtab,
    records: bool,
    context_prec: &BigInt,
    lhs: Expr,
    ts: List<Lexeme>,
) -> Option<(Expr, List<Lexeme>)> {
    if (fuel.clone() == BigInt::ZERO) {
        Option::Some((lhs.clone(), ts.clone()))
    } else {
        {
            let next = ({
                let context_prec_cap = (*context_prec).clone();
                let records_cap = records;
                let tab_cap = tab.clone();
                let fuel_cap = fuel.clone();
                Rc::new(
                    move |a: Expr, b: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                        crate::parser::read_suffix_borrowed(
                            match ((fuel_cap.clone(), <BigInt as One>::one().clone())) {
                                (m, n) => {
                                    if (m <= n) {
                                        BigInt::ZERO
                                    } else {
                                        m - n
                                    }
                                }
                            },
                            tab_cap.clone(),
                            records_cap,
                            &context_prec_cap,
                            a.clone(),
                            b.clone(),
                        )
                    },
                )
            })
                as Rc<dyn Fn(Expr, List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>;
            let args = ({
                let tab_cap = tab.clone();
                let fuel_cap = fuel.clone();
                Rc::new(move |body: List<Lexeme>| -> Option<List<Expr>> {
                    whole(
                        ({
                            let tab_capa = tab_cap.clone();
                            let fuel_capa = fuel_cap.clone();
                            let body_cap = body.clone();
                            Rc::new(
                                move |a: List<Lexeme>| -> Option<(List<Expr>, List<Lexeme>)> {
                                    delimited_list(
                                        suc(size_list(body_cap.clone())),
                                        ({
                                            let tab_capb = tab_capa.clone();
                                            let fuel_capb = fuel_capa.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                                  read_expr(match ((fuel_capb.clone(), <BigInt as One>::one().clone())) {
                                      (m, n) => if (m <= n) {
                                        BigInt::ZERO
                                      } else {
                                        m - n
                                      }
                                    }, tab_capb.clone(), true, BigInt::ZERO, aa.clone())
                                })
                                        })
                                            as Rc<
                                                dyn Fn(
                                                    List<Lexeme>,
                                                )
                                                    -> Option<(Expr, List<Lexeme>)>,
                                            >,
                                        a.clone(),
                                    )
                                },
                            )
                        })
                            as Rc<dyn Fn(List<Lexeme>) -> Option<(List<Expr>, List<Lexeme>)>>,
                        body.clone(),
                    )
                })
            }) as Rc<dyn Fn(List<Lexeme>) -> Option<List<Expr>>>;
            match (crate::Bytes::uncons(ts.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => Option::Some((lhs.clone(), ts.clone())),
                Option::Some((Lexeme::Atom(LexKind::NameTok, s), ys)) => {
                    if (crate::Bytes::text_equal(
                        s.clone(),
                        identity::<List<u8>>(List::literal(b"as")),
                    ) && (*context_prec).clone() <= cast_precedence())
                    {
                        crate::runtime::Option::bind_borrowed(
                            &read_type(ty_fuel(ts.clone()), tab.clone(), ys.clone()),
                            ({
                                let lhs_cap = lhs.clone();
                                let next_cap = next.clone();
                                Rc::new(
                                    move |a: (Ty, List<Lexeme>)| -> Option<(Expr, List<Lexeme>)> {
                                        {
                                            let (t, aa) = a.clone();
                                            (*next_cap)(
                                                expr_node(Ekind::ECast(
                                                    Box::new(lhs_cap.clone()),
                                                    t.clone(),
                                                )),
                                                aa.clone(),
                                            )
                                        }
                                    },
                                )
                            })
                                as Rc<dyn Fn((Ty, List<Lexeme>)) -> Option<(Expr, List<Lexeme>)>>,
                        )
                    } else {
                        Option::Some((lhs.clone(), ts.clone()))
                    }
                }
                Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
                    Option::Some((lhs.clone(), ts.clone()))
                }
                Option::Some((Lexeme::Atom(LexKind::PunctTok, s), ys)) => {
                    if (crate::Bytes::text_equal(
                        s.clone(),
                        identity::<List<u8>>(List::literal(b".")),
                    ) && (*context_prec).clone() <= postfix_precedence())
                    {
                        match (crate::Bytes::uncons(ys.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                Option::<(Expr, List<Lexeme>)>::None
                            }
                            Option::Some((y, ysa)) => {
                                match (crate::parser::member_of_borrowed(&tab.clone(), &y.clone()))
                                {
                                    Option::<Member>::None => Option::<(Expr, List<Lexeme>)>::None,
                                    Option::Some(Member::NamedField(m)) => {
                                        crate::runtime::Option::bind_borrowed(
                                            &generic_args(
                                                ty_fuel(ts.clone()),
                                                tab.clone(),
                                                ysa.clone(),
                                            ),
                                            ({
                                                let args_cap = args.clone();
                                                let m_cap = m;
                                                let lhs_cap = lhs.clone();
                                                let next_cap = next.clone();
                                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<(Expr,
                        List<Lexeme>)> {
                        {
                          let (tys, after) = a.clone();
                          match (crate::Bytes::uncons(after.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => if (null(tys.clone())) {
                              (*next_cap)(expr_node(Ekind::EField(Box::new(lhs_cap.clone()),
                                    Member::NamedField(m_cap))), after.clone())
                            } else {
                              Option::<(Expr, List<Lexeme>)>::None
                            }, Option::Some((Lexeme::Atom(_, _), _)) => if (null(tys.clone())) {
                              (*next_cap)(expr_node(Ekind::EField(Box::new(lhs_cap.clone()),
                                    Member::NamedField(m_cap))), after.clone())
                            } else {
                              Option::<(Expr, List<Lexeme>)>::None
                            }, Option::Some((Lexeme::Group(Delim::Round, p0), ysb)) => {
                              let body = *p0;
                              crate::runtime::Option::bind_borrowed(&(*args_cap)(body.clone()),
                                ({
                                    let ys_cap = ysb.clone();
                                    let tys_cap = tys.clone();
                                    let m_capa = m_cap;
                                    let lhs_capa = lhs_cap.clone();
                                    let next_capa = next_cap.clone();
                                    Rc::new(move |values: List<Expr>| -> Option<(Expr, List<Lexeme>)> {
                                        (*next_capa)(expr_node(Ekind::EMethod(Box::new(lhs_capa.clone()),
                                            m_capa, tys_cap.clone(), Box::new(values.clone()), Option::<List<u64>>::None)),
                                          ys_cap.clone())
                                      })
                                  }) as Rc<dyn Fn(List<Expr>) -> Option<(Expr, List<Lexeme>)>>)
                            }, Option::Some((Lexeme::Group(Delim::Square, _), _)) => if (null(tys.clone())) {
                              (*next_cap)(expr_node(Ekind::EField(Box::new(lhs_cap.clone()),
                                    Member::NamedField(m_cap))), after.clone())
                            } else {
                              Option::<(Expr, List<Lexeme>)>::None
                            }, Option::Some((Lexeme::Group(Delim::Curly, _), _)) => if (null(tys.clone())) {
                              (*next_cap)(expr_node(Ekind::EField(Box::new(lhs_cap.clone()),
                                    Member::NamedField(m_cap))), after.clone())
                            } else {
                              Option::<(Expr, List<Lexeme>)>::None
                            }, _ => panic!("non-exhaustive match")
                          }
                        }
                      })
                                            })
                                                as Rc<
                                                    dyn Fn(
                                                        (List<Ty>, List<Lexeme>),
                                                    )
                                                        -> Option<(Expr, List<Lexeme>)>,
                                                >,
                                        )
                                    }
                                    Option::Some(Member::TupleIdx(idx)) => {
                                        if (tuple_index_receiver(lhs.clone())) {
                                            (*next)(
                                                expr_node(Ekind::EField(
                                                    Box::new(lhs.clone()),
                                                    Member::TupleIdx(idx),
                                                )),
                                                ysa.clone(),
                                            )
                                        } else {
                                            Option::<(Expr, List<Lexeme>)>::None
                                        }
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    } else {
                        if ((*context_prec).clone() <= <BigInt as One>::one() && member(identity::<List<List<u8>>>(
                List::cons(identity::<List<u8>>(List::literal(b"=")),
                  identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"+=")),
                      identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"-=")),
                          identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"*=")),
                              identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"/=")),
                                  identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"%=")),
                                      identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"&=")),
                                          identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"|=")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"^=")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"<<=")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b">>=")),
                                            identity::<List<List<u8>>>(List::nil()))))))))))))))))))))))),
              s.clone())) {
            crate::runtime::Option::bind_borrowed(&read_expr(match ((fuel,
                    <BigInt as One>::one().clone())) {
                  (m, n) => if (m <= n) {
                    BigInt::ZERO
                  } else {
                    m - n
                  }
                }, tab.clone(), records, <BigInt as One>::one(), ys.clone()),
              ({
                  let lhs_cap = lhs.clone();
                  let next_cap = next.clone();
                  let s_cap = s.clone();
                  Rc::new(move |a: (Expr, List<Lexeme>)| -> Option<(Expr,
                      List<Lexeme>)> {
                      {
                        let (rhs, after) = a.clone();
                        if (crate::Bytes::text_equal(s_cap.clone(), identity::<List<u8>>(List::literal(b"=")))) {
                          (*next_cap)(expr_node(Ekind::EAssign(Box::new(lhs_cap.clone()),
                                Box::new(rhs.clone()))), after.clone())
                        } else {
                          match (read_operator(butlast(s_cap.clone()))) {
                            Option::<(Bop, BigInt)>::None => Option::<(Expr, List<Lexeme>)>::None,
                            Option::Some((b, _)) => (*next_cap)(expr_node(Ekind::EAssignOp(b.clone(),
                                  Box::new(lhs_cap.clone()), Box::new(rhs.clone()))), after.clone()),
                            _ => panic!("non-exhaustive match")
                          }
                        }
                      }
                    })
                }) as Rc<dyn Fn((Expr, List<Lexeme>)) -> Option<(Expr,
                List<Lexeme>)>>)
          } else {
            match (read_operator(s.clone())) {
              Option::<(Bop, BigInt)>::None => Option::Some((lhs.clone(),
                  ts.clone())), Option::Some((b, p)) => if ((*context_prec).clone() <= p.clone()) {
                crate::runtime::Option::bind_borrowed(&read_expr(match ((fuel,
                        <BigInt as One>::one().clone())) {
                      (m, n) => if (m <= n) {
                        BigInt::ZERO
                      } else {
                        m - n
                      }
                    }, tab.clone(), records, suc(p), ys.clone()), ({
                      let lhs_cap = lhs.clone();
                      let b_cap = b;
                      let next_cap = next.clone();
                      Rc::new(move |a: (Expr, List<Lexeme>)| -> Option<(Expr,
                          List<Lexeme>)> {
                          {
                            let (rhs, aa) = a.clone();
                            (*next_cap)(expr_node(Ekind::EBinOp(b_cap.clone(), Box::new(lhs_cap.clone()),
                                  Box::new(rhs.clone()))), aa.clone())
                          }
                        })
                    }) as Rc<dyn Fn((Expr, List<Lexeme>)) -> Option<(Expr,
                    List<Lexeme>)>>)
              } else {
                Option::Some((lhs.clone(), ts.clone()))
              }, _ => panic!("non-exhaustive match")
            }
          }
                    }
                }
                Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                    Option::Some((lhs.clone(), ts.clone()))
                }
                Option::Some((Lexeme::Group(Delim::Round, p0), ys)) => {
                    let body = *p0;
                    if ((*context_prec).clone() <= postfix_precedence()) {
                        crate::runtime::Option::bind_borrowed(
                            &(*args)(body.clone()),
                            ({
                                let ys_cap = ys.clone();
                                let lhs_cap = lhs.clone();
                                let tab_cap = tab.clone();
                                let next_cap = next.clone();
                                Rc::new(move |values: List<Expr>| -> Option<(Expr, List<Lexeme>)> {
                                    (*next_cap)(
                                        expr_node(call_node(
                                            tab_cap.clone(),
                                            lhs_cap.clone(),
                                            values.clone(),
                                        )),
                                        ys_cap.clone(),
                                    )
                                })
                            })
                                as Rc<dyn Fn(List<Expr>) -> Option<(Expr, List<Lexeme>)>>,
                        )
                    } else {
                        Option::Some((lhs.clone(), ts.clone()))
                    }
                }
                Option::Some((Lexeme::Group(Delim::Square, p0), ys)) => {
                    let body = *p0;
                    if ((*context_prec).clone() <= postfix_precedence()) {
                        crate::runtime::Option::bind_borrowed(
                            &whole(
                                ({
                                    let tab_cap = tab.clone();
                                    Rc::new(
                                        move |a: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                                            read_expr(
                                                match ((
                                                    fuel.clone(),
                                                    <BigInt as One>::one().clone(),
                                                )) {
                                                    (m, n) => {
                                                        if (m <= n) {
                                                            BigInt::ZERO
                                                        } else {
                                                            m - n
                                                        }
                                                    }
                                                },
                                                tab_cap.clone(),
                                                true,
                                                BigInt::ZERO,
                                                a.clone(),
                                            )
                                        },
                                    )
                                })
                                    as Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>,
                                body.clone(),
                            ),
                            ({
                                let ys_cap = ys.clone();
                                let lhs_cap = lhs.clone();
                                let next_cap = next.clone();
                                Rc::new(move |e: Expr| -> Option<(Expr, List<Lexeme>)> {
                                    (*next_cap)(
                                        expr_node(Ekind::EIndex(
                                            Box::new(lhs_cap.clone()),
                                            Box::new(e.clone()),
                                        )),
                                        ys_cap.clone(),
                                    )
                                })
                            })
                                as Rc<dyn Fn(Expr) -> Option<(Expr, List<Lexeme>)>>,
                        )
                    } else {
                        Option::Some((lhs.clone(), ts.clone()))
                    }
                }
                Option::Some((Lexeme::Group(Delim::Curly, _), _)) => {
                    Option::Some((lhs.clone(), ts.clone()))
                }
                _ => panic!("non-exhaustive match"),
            }
        }
    }
}

pub fn read_rust_block(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<Blk> {
    if (fuel.clone() == BigInt::ZERO) {
        if (null(ts.clone())) {
            Option::Some(Blk::Body(
                Box::new(identity::<List<Stmt>>(List::nil())),
                Box::new(Option::<Expr>::None),
            ))
        } else {
            Option::<Blk>::None
        }
    } else {
        {
            let add = Rc::new(move |s: Stmt, eta_arg: Option<Blk>| -> Option<Blk> {
                crate::runtime::Option::map_option_borrowed(
                    ({
                        let s_cap = s.clone();
                        Rc::new(move |a: Blk| -> Blk {
                            {
                                let Blk::Body(p0, p1) = a.clone();
                                {
                                    let ss = *p0;
                                    let aa = *p1;
                                    Blk::Body(
                                        Box::new(identity::<List<Stmt>>(List::cons(
                                            s_cap.clone(),
                                            ss.clone(),
                                        ))),
                                        Box::new(aa.clone()),
                                    )
                                }
                            }
                        })
                    }) as Rc<dyn Fn(Blk) -> Blk>,
                    &eta_arg,
                )
            }) as Rc<dyn Fn(Stmt, Option<Blk>) -> Option<Blk>>;
            let parse = ({
                let tab_cap = tab.clone();
                let fuel_cap = fuel.clone();
                Rc::new(move |a: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                    read_expr(
                        match ((fuel_cap.clone(), <BigInt as One>::one().clone())) {
                            (m, n) => {
                                if (m <= n) {
                                    BigInt::ZERO
                                } else {
                                    m - n
                                }
                            }
                        },
                        tab_cap.clone(),
                        true,
                        BigInt::ZERO,
                        a.clone(),
                    )
                })
            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Expr, List<Lexeme>)>>;
            let statement_end = Rc::new(move |a: List<Lexeme>| -> (List<Lexeme>, List<Lexeme>) {
                split_plain(ty_sym(identity::<List<u8>>(List::literal(b";"))), a.clone())
            })
                as Rc<dyn Fn(List<Lexeme>) -> (List<Lexeme>, List<Lexeme>)>;
            match (crate::Bytes::uncons(ts.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(Blk::Body(
                    Box::new(identity::<List<Stmt>>(List::nil())),
                    Box::new(Option::<Expr>::None),
                )),
                Option::Some((y, ys)) => {
                    if (<Lexeme as Equal>::equal(
                        y.clone(),
                        ty_sym(identity::<List<u8>>(List::literal(b";"))),
                    )) {
                        read_rust_block(
                            match ((fuel, <BigInt as One>::one().clone())) {
                                (m, n) => {
                                    if (m <= n) {
                                        BigInt::ZERO
                                    } else {
                                        m - n
                                    }
                                }
                            },
                            tab.clone(),
                            ys.clone(),
                        )
                    } else {
                        if (<Lexeme as Equal>::equal(
                            y.clone(),
                            token_name(identity::<List<u8>>(List::literal(b"let"))),
                        )) {
                            match ((*statement_end)(ys.clone())) {
                                (binding_tokens, tail) => {
                                    crate::runtime::Option::bind_borrowed(
                                        &after_token(
                                            ty_sym(identity::<List<u8>>(List::literal(b";"))),
                                            tail.clone(),
                                        ),
                                        ({
                                            let fuel_cap = fuel;
                                            let add_cap = add;
                                            let parse_cap = parse;
                                            let tab_cap = tab.clone();
                                            let ts_cap = ts.clone();
                                            let binding_tokens_cap = binding_tokens.clone();
                                            Rc::new(move |more: List<Lexeme>| -> Option<Blk> {
                                                {
                                                    let (left, rhs) = split_plain(
                                                        ty_sym(identity::<List<u8>>(
                                                            List::literal(b"="),
                                                        )),
                                                        binding_tokens_cap.clone(),
                                                    );
                                                    {
                                                        let (p, annotation) = split_plain(
                                                            ty_sym(identity::<List<u8>>(
                                                                List::literal(b":"),
                                                            )),
                                                            left.clone(),
                                                        );
                                                        bind(
                                                            read_pattern(
                                                                ty_fuel(ts_cap.clone()),
                                                                tab_cap.clone(),
                                                                p.clone(),
                                                            ),
                                                            ({
                                                                let more_cap = more.clone();
                                                                let fuel_capa = fuel_cap.clone();
                                                                let add_capa = add_cap.clone();
                                                                let parse_capa = parse_cap.clone();
                                                                let rhs_cap = rhs.clone();
                                                                let tab_capa = tab_cap.clone();
                                                                let ts_capa = ts_cap.clone();
                                                                let annotation_cap =
                                                                    annotation.clone();
                                                                Rc::new(
                                                                    move |pat: Pat| -> Option<Blk> {
                                                                        bind(if (null(annotation_cap.clone())) {
                                          Option::Some(Option::<Ty>::None)
                                        } else {
                                          crate::runtime::Option::map_option_borrowed(Rc::new(move |a: Ty| -> Option<Ty> {
                                            Option::Some(a.clone())
                                            }) as Rc<dyn Fn(Ty) -> Option<Ty>>, &whole(({
                                            let tab_capb = tab_capa.clone();
                                            let ts_capb = ts_capa.clone();
                                            Rc::new(move |a: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                            read_type(ty_fuel(ts_capb.clone()), tab_capb.clone(),
                                            a.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>>,
                                            tl(annotation_cap.clone())))
                                        }, ({
                                            let more_capa = more_cap.clone();
                                            let tab_capb = tab_capa.clone();
                                            let fuel_capb = fuel_capa.clone();
                                            let pat_cap = pat.clone();
                                            let add_capb = add_capa.clone();
                                            let parse_capb = parse_capa.clone();
                                            let rhs_capa = rhs_cap.clone();
                                            Rc::new(move |ty: Option<Ty>| -> Option<Blk> {
                                            crate::runtime::Option::bind_borrowed(&(if (null(rhs_capa.clone())) {
                                            Option::Some(Option::<Expr>::None)
                                            } else {
                                            crate::runtime::Option::map_option_borrowed(Rc::new(move |a: Expr| -> Option<Expr> {
                                            Option::Some(a.clone())
                                            }) as Rc<dyn Fn(Expr) -> Option<Expr>>, &whole(parse_capb.clone(),
                                            tl(rhs_capa.clone())))
                                            }), ({
                                            let more_capb = more_capa.clone();
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            let ty_cap = ty.clone();
                                            let pat_capa = pat_cap.clone();
                                            let add_capc = add_capb.clone();
                                            Rc::new(move |init: Option<Expr>| -> Option<Blk> {
                                            (*add_capc)(Stmt::SLet(pat_capa.clone(), ty_cap.clone(),
                                            Box::new(init.clone())), read_rust_block(match ((fuel_capc.clone(),
                                            <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capc.clone(), more_capb.clone()))
                                            })
                                            }) as Rc<dyn Fn(Option<Expr>) -> Option<Blk>>)
                                            })
                                          }) as Rc<dyn Fn(Option<Ty>) -> Option<Blk>>)
                                                                    },
                                                                )
                                                            })
                                                                as Rc<dyn Fn(Pat) -> Option<Blk>>,
                                                        )
                                                    }
                                                }
                                            })
                                        })
                                            as Rc<dyn Fn(List<Lexeme>) -> Option<Blk>>,
                                    )
                                }
                                _ => panic!("non-exhaustive match"),
                            }
                        } else {
                            if (<Lexeme as Equal>::equal(
                                y.clone(),
                                token_name(identity::<List<u8>>(List::literal(b"return"))),
                            )) {
                                match ((*statement_end)(ys.clone())) {
                                    (value, tail) => crate::runtime::Option::bind_borrowed(
                                        &(if (null(value.clone())) {
                                            Option::Some(Option::<Expr>::None)
                                        } else {
                                            crate::runtime::Option::map_option_borrowed(
                                                Rc::new(move |a: Expr| -> Option<Expr> {
                                                    Option::Some(a.clone())
                                                })
                                                    as Rc<dyn Fn(Expr) -> Option<Expr>>,
                                                &whole(parse, value.clone()),
                                            )
                                        }),
                                        ({
                                            let tail_cap = tail.clone();
                                            let tab_cap = tab.clone();
                                            Rc::new(move |e: Option<Expr>| -> Option<Blk> {
                                                (*add)(
                                                    Stmt::SReturn(Box::new(e.clone())),
                                                    read_rust_block(
                                                        match ((
                                                            fuel.clone(),
                                                            <BigInt as One>::one().clone(),
                                                        )) {
                                                            (m, n) => {
                                                                if (m <= n) {
                                                                    BigInt::ZERO
                                                                } else {
                                                                    m - n
                                                                }
                                                            }
                                                        },
                                                        tab_cap.clone(),
                                                        if (null(tail_cap.clone())) {
                                                            identity::<List<Lexeme>>(List::nil())
                                                        } else {
                                                            tl(tail_cap.clone())
                                                        },
                                                    ),
                                                )
                                            })
                                        })
                                            as Rc<dyn Fn(Option<Expr>) -> Option<Blk>>,
                                    ),
                                    _ => panic!("non-exhaustive match"),
                                }
                            } else {
                                if (<Lexeme as Equal>::equal(
                                    y.clone(),
                                    token_name(identity::<List<u8>>(List::literal(b"break"))),
                                ) || <Lexeme as Equal>::equal(
                                    y.clone(),
                                    token_name(identity::<List<u8>>(List::literal(b"continue"))),
                                )) {
                                    crate::runtime::Option::bind_borrowed(
                                        &(if (null(ys.clone())) {
                                            Option::Some(identity::<List<Lexeme>>(List::nil()))
                                        } else {
                                            after_token(
                                                ty_sym(identity::<List<u8>>(List::literal(b";"))),
                                                ys.clone(),
                                            )
                                        }),
                                        ({
                                            let tab_cap = tab.clone();
                                            let fuel_cap = fuel;
                                            let y_cap = y.clone();
                                            Rc::new(move |more: List<Lexeme>| -> Option<Blk> {
                                                (*add)(
                                                    if (<Lexeme as Equal>::equal(
                                                        y_cap.clone(),
                                                        token_name(identity::<List<u8>>(
                                                            List::literal(b"break"),
                                                        )),
                                                    )) {
                                                        Stmt::SBreak
                                                    } else {
                                                        Stmt::SContinue
                                                    },
                                                    read_rust_block(
                                                        match ((
                                                            fuel_cap.clone(),
                                                            <BigInt as One>::one().clone(),
                                                        )) {
                                                            (m, n) => {
                                                                if (m <= n) {
                                                                    BigInt::ZERO
                                                                } else {
                                                                    m - n
                                                                }
                                                            }
                                                        },
                                                        tab_cap.clone(),
                                                        more.clone(),
                                                    ),
                                                )
                                            })
                                        })
                                            as Rc<dyn Fn(List<Lexeme>) -> Option<Blk>>,
                                    )
                                } else {
                                    if (<Lexeme as Equal>::equal(
                                        y.clone(),
                                        token_name(identity::<List<u8>>(List::literal(b"fn"))),
                                    )) {
                                        bind(
                                            read_fn_sig(
                                                ty_fuel(ts.clone()),
                                                tab.clone(),
                                                ys.clone(),
                                            ),
                                            ({
                                                let add_cap = add;
                                                let tab_cap = tab.clone();
                                                Rc::new(
                                                    move |a: (FnSig, List<Lexeme>)| -> Option<Blk> {
                                                        {
                                                            let (siga, tail) = a.clone();
                                                            crate::runtime::Option::bind_borrowed(
                                                                &take_block(tail.clone()),
                                                                ({
                                                                    let sig_cap = siga.clone();
                                                                    let add_capa = add_cap.clone();
                                                                    let tab_capa = tab_cap.clone();
                                                                    let fuel_capa = fuel.clone();
                                                                    Rc::new(move |aa: (List<Lexeme>, List<Lexeme>)| -> Option<Blk> {
                                        {
                                          let (body, more) = aa.clone();
                                          bind(read_rust_block(match ((fuel_capa.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capa.clone(), body.clone()), ({
                                            let more_cap = more.clone();
                                            let tab_capb = tab_capa.clone();
                                            let fuel_capb = fuel_capa.clone();
                                            let sig_capa = sig_cap.clone();
                                            let add_capb = add_capa.clone();
                                            Rc::new(move |b: Blk| -> Option<Blk> {
                                            (*add_capb)(Stmt::SLocalFn(Box::new(FnDecl::FnDecl(identity::<List<Attr>>(List::nil()),
                                            Vis::Priv, sig_capa.clone(), Box::new(b.clone())))),
                                            read_rust_block(match ((fuel_capb.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capb.clone(), more_cap.clone()))
                                            })
                                            }) as Rc<dyn Fn(Blk) -> Option<Blk>>)
                                        }
                                      })
                                                                })
                                                                    as Rc<
                                                                        dyn Fn(
                                                                            (
                                                                                List<Lexeme>,
                                                                                List<Lexeme>,
                                                                            ),
                                                                        )
                                                                            -> Option<Blk>,
                                                                    >,
                                                            )
                                                        }
                                                    },
                                                )
                                            })
                                                as Rc<dyn Fn((FnSig, List<Lexeme>)) -> Option<Blk>>,
                                        )
                                    } else {
                                        bind(
                                            read_statement_expr(
                                                ({
                                                    let tab_cap = tab.clone();
                                                    let fuel_cap = fuel.clone();
                                                    Rc::new(move |a: List<Lexeme>| -> Option<(Expr, List<Lexeme>)> {
                              read_prefix(match ((fuel_cap.clone(), <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, tab_cap.clone(), true, a.clone())
                            })
                                                })
                                                    as Rc<
                                                        dyn Fn(
                                                            List<Lexeme>,
                                                        )
                                                            -> Option<(Expr, List<Lexeme>)>,
                                                    >,
                                                ({
                                                    let tab_cap = tab.clone();
                                                    let fuel_cap = fuel.clone();
                                                    Rc::new(move |a: Expr, b: List<Lexeme>| -> Option<(Expr,
                              List<Lexeme>)> {
                              crate::parser::read_suffix_borrowed(match ((fuel_cap.clone(),
                                    <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, tab_cap.clone(), true, &BigInt::ZERO, a.clone(), b.clone())
                            })
                                                })
                                                    as Rc<
                                                        dyn Fn(
                                                            Expr,
                                                            List<Lexeme>,
                                                        )
                                                            -> Option<(Expr, List<Lexeme>)>,
                                                    >,
                                                ts.clone(),
                                            ),
                                            ({
                                                let tab_cap = tab.clone();
                                                Rc::new(
                                                    move |a: (Expr, List<Lexeme>)| -> Option<Blk> {
                                                        {
                                                            let (e, tail) = a.clone();
                                                            if (null(tail.clone())) {
                                                                Option::Some(Blk::Body(
                                                                    Box::new(
                                                                        identity::<List<Stmt>>(
                                                                            List::nil(),
                                                                        ),
                                                                    ),
                                                                    Box::new(Option::Some(
                                                                        e.clone(),
                                                                    )),
                                                                ))
                                                            } else {
                                                                if (ty_starts(
                                                                    ty_sym(identity::<List<u8>>(
                                                                        List::literal(b";"),
                                                                    )),
                                                                    tail.clone(),
                                                                )) {
                                                                    (*add)(Stmt::SExpr(Box::new(e.clone()), true), read_rust_block(match ((fuel.clone(),
                                          <BigInt as One>::one().clone())) {
                                        (m, n) => if (m <= n) {
                                          BigInt::ZERO
                                        } else {
                                          m - n
                                        }
                                      }, tab_cap.clone(), tl(tail.clone())))
                                                                } else {
                                                                    if (block_expression(e.clone()))
                                                                    {
                                                                        (*add)(Stmt::SExpr(Box::new(e.clone()), false), read_rust_block(match ((fuel.clone(),
                                            <BigInt as One>::one().clone())) {
                                          (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                          } else {
                                            m - n
                                          }
                                        }, tab_cap.clone(), tail.clone()))
                                                                    } else {
                                                                        Option::<Blk>::None
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    },
                                                )
                                            })
                                                as Rc<dyn Fn((Expr, List<Lexeme>)) -> Option<Blk>>,
                                        )
                                    }
                                }
                            }
                        }
                    }
                }
                _ => panic!("non-exhaustive match"),
            }
        }
    }
}

pub fn read_if_else(
    fuel: BigInt,
    tab: Symtab,
    ts: List<Lexeme>,
) -> Option<(Option<Expr>, List<Lexeme>)> {
    if (fuel.clone() == BigInt::ZERO) {
        Option::<(Option<Expr>, List<Lexeme>)>::None
    } else {
        if (ty_starts(
            token_name(identity::<List<u8>>(List::literal(b"else"))),
            ts.clone(),
        )) {
            match (crate::Bytes::uncons(tl(ts.clone()))) {
                Option::<(Lexeme, List<Lexeme>)>::None => {
                    if (ty_starts(
                        token_name(identity::<List<u8>>(List::literal(b"if"))),
                        identity::<List<Lexeme>>(List::nil()),
                    )) {
                        crate::runtime::Option::map_option_borrowed(
                            Rc::new(
                                move |a: (Expr, List<Lexeme>)| -> (Option<Expr>, List<Lexeme>) {
                                    apfst(
                                        Rc::new(move |aa: Expr| -> Option<Expr> {
                                            Option::Some(aa.clone())
                                        })
                                            as Rc<dyn Fn(Expr) -> Option<Expr>>,
                                        a.clone(),
                                    )
                                },
                            )
                                as Rc<dyn Fn((Expr, List<Lexeme>)) -> (Option<Expr>, List<Lexeme>)>,
                            &read_prefix(
                                match ((fuel, <BigInt as One>::one().clone())) {
                                    (m, n) => {
                                        if (m <= n) {
                                            BigInt::ZERO
                                        } else {
                                            m - n
                                        }
                                    }
                                },
                                tab.clone(),
                                true,
                                identity::<List<Lexeme>>(List::nil()),
                            ),
                        )
                    } else {
                        Option::<(Option<Expr>, List<Lexeme>)>::None
                    }
                }
                Option::Some((Lexeme::Atom(lex_kind, listb), ys)) => {
                    if (ty_starts(
                        token_name(identity::<List<u8>>(List::literal(b"if"))),
                        identity::<List<Lexeme>>(List::cons(
                            Lexeme::Atom(lex_kind.clone(), listb.clone()),
                            ys.clone(),
                        )),
                    )) {
                        crate::runtime::Option::map_option_borrowed(
                            Rc::new(
                                move |a: (Expr, List<Lexeme>)| -> (Option<Expr>, List<Lexeme>) {
                                    apfst(
                                        Rc::new(move |aa: Expr| -> Option<Expr> {
                                            Option::Some(aa.clone())
                                        })
                                            as Rc<dyn Fn(Expr) -> Option<Expr>>,
                                        a.clone(),
                                    )
                                },
                            )
                                as Rc<dyn Fn((Expr, List<Lexeme>)) -> (Option<Expr>, List<Lexeme>)>,
                            &read_prefix(
                                match ((fuel, <BigInt as One>::one().clone())) {
                                    (m, n) => {
                                        if (m <= n) {
                                            BigInt::ZERO
                                        } else {
                                            m - n
                                        }
                                    }
                                },
                                tab.clone(),
                                true,
                                identity::<List<Lexeme>>(List::cons(
                                    Lexeme::Atom(lex_kind.clone(), listb.clone()),
                                    ys.clone(),
                                )),
                            ),
                        )
                    } else {
                        Option::<(Option<Expr>, List<Lexeme>)>::None
                    }
                }
                Option::Some((Lexeme::Group(Delim::Round, p0), ys)) => {
                    let body = *p0;
                    if (ty_starts(
                        token_name(identity::<List<u8>>(List::literal(b"if"))),
                        identity::<List<Lexeme>>(List::cons(
                            Lexeme::Group(Delim::Round, Box::new(body.clone())),
                            ys.clone(),
                        )),
                    )) {
                        crate::runtime::Option::map_option_borrowed(
                            Rc::new(
                                move |a: (Expr, List<Lexeme>)| -> (Option<Expr>, List<Lexeme>) {
                                    apfst(
                                        Rc::new(move |aa: Expr| -> Option<Expr> {
                                            Option::Some(aa.clone())
                                        })
                                            as Rc<dyn Fn(Expr) -> Option<Expr>>,
                                        a.clone(),
                                    )
                                },
                            )
                                as Rc<dyn Fn((Expr, List<Lexeme>)) -> (Option<Expr>, List<Lexeme>)>,
                            &read_prefix(
                                match ((fuel, <BigInt as One>::one().clone())) {
                                    (m, n) => {
                                        if (m <= n) {
                                            BigInt::ZERO
                                        } else {
                                            m - n
                                        }
                                    }
                                },
                                tab.clone(),
                                true,
                                identity::<List<Lexeme>>(List::cons(
                                    Lexeme::Group(Delim::Round, Box::new(body.clone())),
                                    ys.clone(),
                                )),
                            ),
                        )
                    } else {
                        Option::<(Option<Expr>, List<Lexeme>)>::None
                    }
                }
                Option::Some((Lexeme::Group(Delim::Square, p0), ys)) => {
                    let body = *p0;
                    if (ty_starts(
                        token_name(identity::<List<u8>>(List::literal(b"if"))),
                        identity::<List<Lexeme>>(List::cons(
                            Lexeme::Group(Delim::Square, Box::new(body.clone())),
                            ys.clone(),
                        )),
                    )) {
                        crate::runtime::Option::map_option_borrowed(
                            Rc::new(
                                move |a: (Expr, List<Lexeme>)| -> (Option<Expr>, List<Lexeme>) {
                                    apfst(
                                        Rc::new(move |aa: Expr| -> Option<Expr> {
                                            Option::Some(aa.clone())
                                        })
                                            as Rc<dyn Fn(Expr) -> Option<Expr>>,
                                        a.clone(),
                                    )
                                },
                            )
                                as Rc<dyn Fn((Expr, List<Lexeme>)) -> (Option<Expr>, List<Lexeme>)>,
                            &read_prefix(
                                match ((fuel, <BigInt as One>::one().clone())) {
                                    (m, n) => {
                                        if (m <= n) {
                                            BigInt::ZERO
                                        } else {
                                            m - n
                                        }
                                    }
                                },
                                tab.clone(),
                                true,
                                identity::<List<Lexeme>>(List::cons(
                                    Lexeme::Group(Delim::Square, Box::new(body.clone())),
                                    ys.clone(),
                                )),
                            ),
                        )
                    } else {
                        Option::<(Option<Expr>, List<Lexeme>)>::None
                    }
                }
                Option::Some((Lexeme::Group(Delim::Curly, p0), ys)) => {
                    let body = *p0;
                    crate::runtime::Option::map_option_borrowed(
                        ({
                            let ys_cap = ys.clone();
                            Rc::new(move |b: Blk| -> (Option<Expr>, List<Lexeme>) {
                                (
                                    Option::Some(expr_node(Ekind::EBlock(Box::new(b)))),
                                    ys_cap.clone(),
                                )
                            })
                        })
                            as Rc<dyn Fn(Blk) -> (Option<Expr>, List<Lexeme>)>,
                        &read_rust_block(
                            match ((fuel, <BigInt as One>::one().clone())) {
                                (m, n) => {
                                    if (m <= n) {
                                        BigInt::ZERO
                                    } else {
                                        m - n
                                    }
                                }
                            },
                            tab.clone(),
                            body.clone(),
                        ),
                    )
                }
                _ => panic!("non-exhaustive match"),
            }
        } else {
            Option::Some((Option::<Expr>::None, ts.clone()))
        }
    }
}

pub fn expression_fuel(ts: List<Lexeme>) -> BigInt {
    (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2]).clone()) {
        k => {
            if (k <= BigInt::ZERO) {
                BigInt::ZERO
            } else {
                k
            }
        }
    }) * ty_fuel(ts.clone())
}

pub fn whole<A>(
    r: Rc<dyn Fn(List<Lexeme>) -> Option<(A, List<Lexeme>)>>,
    ts: List<Lexeme>,
) -> Option<A>
where
    A: Clone + 'static,
{
    match ((*r)(ts.clone())) {
        Option::<(A, List<Lexeme>)>::None => Option::<A>::None,
        Option::Some((x, xs)) => match (crate::Bytes::uncons(xs.clone())) {
            Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(x.clone()),
            Option::Some((_, _)) => Option::<A>::None,
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn symbol(tab: Symtab, s: List<u8>) -> Option<u64> {
    lookup_symbol(tab.clone(), source_bytes(s.clone()))
}

pub fn ty_angle_delta(x0: Lexeme) -> (BigInt, BigInt) {
    crate::parser::ty_angle_delta_borrowed(&x0)
}

pub(crate) fn ty_angle_delta_borrowed(x0: &Lexeme) -> (BigInt, BigInt) {
    match (x0) {
        Lexeme::Atom(LexKind::PunctTok, s) => {
            if (crate::Bytes::text_equal((*s).clone(), identity::<List<u8>>(List::literal(b"<")))) {
                (<BigInt as One>::one(), BigInt::ZERO)
            } else {
                if (crate::Bytes::text_equal(
                    (*s).clone(),
                    identity::<List<u8>>(List::literal(b"<<")),
                )) {
                    (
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
                        BigInt::ZERO,
                    )
                } else {
                    if (crate::Bytes::text_equal(
                        (*s).clone(),
                        identity::<List<u8>>(List::literal(b">")),
                    )) {
                        (BigInt::ZERO, <BigInt as One>::one())
                    } else {
                        if (crate::Bytes::text_equal(
                            (*s).clone(),
                            identity::<List<u8>>(List::literal(b">>")),
                        )) {
                            (
                                BigInt::ZERO,
                                match (num_bigint::BigInt::from_bytes_be(
                                    num_bigint::Sign::Plus,
                                    &[2],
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
                            )
                        } else {
                            (BigInt::ZERO, BigInt::ZERO)
                        }
                    }
                }
            }
        }
        Lexeme::Atom(LexKind::NameTok, _) => (BigInt::ZERO, BigInt::ZERO),
        Lexeme::Atom(LexKind::LiteralTok, _) => (BigInt::ZERO, BigInt::ZERO),
        Lexeme::Atom(LexKind::CommentTok, _) => (BigInt::ZERO, BigInt::ZERO),
        Lexeme::Group(_, _) => (BigInt::ZERO, BigInt::ZERO),
    }
}

pub fn ty_same_atom(x0: Lexeme, x1: Lexeme) -> bool {
    crate::parser::ty_same_atom_borrowed(&x0, &x1)
}

pub(crate) fn ty_same_atom_borrowed(x0: &Lexeme, x1: &Lexeme) -> bool {
    match ((x0, x1)) {
        (Lexeme::Atom(k, s), Lexeme::Atom(l, v)) => {
            crate::parser::equal_lex_kind_borrowed(k, l)
                && crate::Bytes::text_equal((*s).clone(), (*v).clone())
        }
        (Lexeme::Group(_, _), _) => false,
        (_, Lexeme::Group(_, _)) => false,
    }
}

pub fn ty_split_aux(
    x1ca: Lexeme,
    x2ca: BigInt,
    x3ca: List<Lexeme>,
    xa: List<Lexeme>,
) -> List<List<Lexeme>> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => identity::<List<List<Lexeme>>>(List::cons(
            rev(x3ca.clone()),
            identity::<List<List<Lexeme>>>(List::nil()),
        )),
        Option::Some((y, ys)) => {
            if (x2ca.clone() == BigInt::ZERO
                && crate::parser::ty_same_atom_borrowed(&y.clone(), &x1ca.clone()))
            {
                identity::<List<List<Lexeme>>>(List::cons(
                    rev(x3ca.clone()),
                    ty_split_aux(
                        x1ca.clone(),
                        BigInt::ZERO,
                        identity::<List<Lexeme>>(List::nil()),
                        ys.clone(),
                    ),
                ))
            } else {
                {
                    let (a, b) = crate::parser::ty_angle_delta_borrowed(&y.clone());
                    ty_split_aux(
                        x1ca.clone(),
                        {
                            let (m, n) = (x2ca + a, b);
                            if (m <= n) { BigInt::ZERO } else { m - n }
                        },
                        identity::<List<Lexeme>>(List::cons(y.clone(), x3ca.clone())),
                        ys.clone(),
                    )
                }
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn ty_parts(sep: Lexeme, ts: List<Lexeme>) -> List<List<Lexeme>> {
    ty_split_aux(
        sep.clone(),
        BigInt::ZERO,
        identity::<List<Lexeme>>(List::nil()),
        ts.clone(),
    )
}

pub fn ty_sym(x: List<u8>) -> Lexeme {
    Lexeme::Atom(LexKind::PunctTok, x.clone())
}

pub fn ty_csv(ts: List<Lexeme>) -> List<List<Lexeme>> {
    let ps = ty_parts(
        ty_sym(identity::<List<u8>>(List::literal(b","))),
        ts.clone(),
    );
    if (null(last(ps.clone()))) {
        butlast(ps.clone())
    } else {
        ps.clone()
    }
}

pub fn ty_sum(xa: List<BigInt>) -> BigInt {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(BigInt, List<BigInt>)>::None => BigInt::ZERO,
        Option::Some((y, ys)) => y + ty_sum(ys.clone()),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn ty_node_count(x0: Lexeme) -> BigInt {
    match (x0) {
        Lexeme::Atom(_, _) => <BigInt as One>::one(),
        Lexeme::Group(_, p0) => {
            let ts = *p0;
            suc(ty_sum(mapa(
                Rc::new(move |a: Lexeme| -> BigInt { ty_node_count(a.clone()) })
                    as Rc<dyn Fn(Lexeme) -> BigInt>,
                ts.clone(),
            )))
        }
    }
}

pub fn ty_fuel(ts: List<Lexeme>) -> BigInt {
    (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2]).clone()) {
        k => {
            if (k <= BigInt::ZERO) {
                BigInt::ZERO
            } else {
                k
            }
        }
    }) * suc(ty_sum(mapa(
        Rc::new(move |a: Lexeme| -> BigInt { ty_node_count(a.clone()) })
            as Rc<dyn Fn(Lexeme) -> BigInt>,
        ts.clone(),
    )))
}

pub fn literal_line_endings(xa: List<u8>) -> List<u8> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(u8, List<u8>)>::None => identity::<List<u8>>(List::nil()),
        Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
            Option::<(u8, List<u8>)>::None => {
                identity::<List<u8>>(List::cons(y, identity::<List<u8>>(List::nil())))
            }
            Option::Some((ya, ysa)) => {
                if (y == b'\r' && ya == b'\n') {
                    identity::<List<u8>>(List::cons(ya, literal_line_endings(ysa.clone())))
                } else {
                    identity::<List<u8>>(List::cons(
                        y,
                        literal_line_endings(identity::<List<u8>>(List::cons(ya, ysa.clone()))),
                    ))
                }
            }
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn int_types() -> List<(List<u8>, IntTy)> {
    identity::<List<(List<u8>, IntTy)>>(List::cons(
        (identity::<List<u8>>(List::literal(b"u8")), IntTy::U8),
        identity::<List<(List<u8>, IntTy)>>(List::cons(
            (identity::<List<u8>>(List::literal(b"u16")), IntTy::U16),
            identity::<List<(List<u8>, IntTy)>>(List::cons(
                (identity::<List<u8>>(List::literal(b"u32")), IntTy::U32),
                identity::<List<(List<u8>, IntTy)>>(List::cons(
                    (identity::<List<u8>>(List::literal(b"u64")), IntTy::U64),
                    identity::<List<(List<u8>, IntTy)>>(List::cons(
                        (identity::<List<u8>>(List::literal(b"u128")), IntTy::U128),
                        identity::<List<(List<u8>, IntTy)>>(List::cons(
                            (identity::<List<u8>>(List::literal(b"usize")), IntTy::Usize),
                            identity::<List<(List<u8>, IntTy)>>(List::cons(
                                (identity::<List<u8>>(List::literal(b"i8")), IntTy::I8),
                                identity::<List<(List<u8>, IntTy)>>(List::cons(
                                    (identity::<List<u8>>(List::literal(b"i16")), IntTy::I16),
                                    identity::<List<(List<u8>, IntTy)>>(List::cons(
                                        (identity::<List<u8>>(List::literal(b"i32")), IntTy::I32),
                                        identity::<List<(List<u8>, IntTy)>>(List::cons(
                                            (
                                                identity::<List<u8>>(List::literal(b"i64")),
                                                IntTy::I64,
                                            ),
                                            identity::<List<(List<u8>, IntTy)>>(List::cons(
                                                (
                                                    identity::<List<u8>>(List::literal(b"i128")),
                                                    IntTy::I128,
                                                ),
                                                identity::<List<(List<u8>, IntTy)>>(List::cons(
                                                    (
                                                        identity::<List<u8>>(List::literal(
                                                            b"isize",
                                                        )),
                                                        IntTy::Isize,
                                                    ),
                                                    identity::<List<(List<u8>, IntTy)>>(List::nil()),
                                                )),
                                            )),
                                        )),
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

pub fn decode_integer(s: List<u8>) -> Option<(BigInt, Option<IntTy>)> {
    match (crate::runtime::Product_Type::fst_borrowed(&identity::<(List<u8>, List<u8>)>(
        crate::Bytes::text_split(
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
            s.clone(),
        ),
    ))) {
        prefix => match (if (crate::Bytes::text_equal(
            prefix.clone(),
            identity::<List<u8>>(List::literal(b"0x")),
        )) {
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[16]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            }
        } else {
            if (crate::Bytes::text_equal(
                prefix.clone(),
                identity::<List<u8>>(List::literal(b"0o")),
            )) {
                match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[8]).clone()) {
                    k => {
                        if (k <= BigInt::ZERO) {
                            BigInt::ZERO
                        } else {
                            k
                        }
                    }
                }
            } else {
                if (crate::Bytes::text_equal(
                    prefix.clone(),
                    identity::<List<u8>>(List::literal(b"0b")),
                )) {
                    match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2]).clone())
                    {
                        k => {
                            if (k <= BigInt::ZERO) {
                                BigInt::ZERO
                            } else {
                                k
                            }
                        }
                    }
                } else {
                    match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]).clone())
                    {
                        k => {
                            if (k <= BigInt::ZERO) {
                                BigInt::ZERO
                            } else {
                                k
                            }
                        }
                    }
                }
            }
        }) {
            radix => match (if (radix.clone()
                == (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]).clone())
                {
                    k => {
                        if (k <= BigInt::ZERO) {
                            BigInt::ZERO
                        } else {
                            k
                        }
                    }
                })) {
                s.clone()
            } else {
                crate::runtime::Product_Type::snd_borrowed(&identity::<(List<u8>, List<u8>)>(
                    crate::Bytes::text_split(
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
                        s.clone(),
                    ),
                ))
            }) {
                text => match (crate::runtime::Product_Type::fst_borrowed(&identity::<(
                    List<u8>,
                    List<u8>,
                )>(
                    crate::Bytes::text_split(
                        radix.clone(),
                        identity::<List<u8>>(List::literal(b"0123456789abcdef")),
                    ),
                ))) {
                    allowed => {
                        let is_digit = ({
                            let radix_cap = radix.clone();
                            let allowed_cap = allowed.clone();
                            Rc::new(move |c: u8| -> bool {
                                member(allowed_cap.clone(), c)
                                    || radix_cap.clone()
                                        == (match (num_bigint::BigInt::from_bytes_be(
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
                                        })
                                        && member(identity::<List<u8>>(List::literal(b"ABCDEF")), c)
                            })
                        }) as Rc<dyn Fn(u8) -> bool>;
                        match (identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
                            ({
                                let is_digit_cap = is_digit.clone();
                                Rc::new(move |c: u8| -> bool { (*is_digit_cap)(c) || c == b'_' })
                            }) as Rc<dyn Fn(u8) -> bool>,
                            text.clone(),
                        ))) {
                            (digits, suffix) => {
                                let n = foldl(
                                    ({
                                        let radix_cap = radix.clone();
                                        Rc::new(move |v: BigInt, c: u8| -> BigInt {
                                            v * radix_cap.clone() + lx_hex_value(c)
                                        })
                                    })
                                        as Rc<dyn Fn(BigInt, u8) -> BigInt>,
                                    BigInt::ZERO,
                                    filter(is_digit.clone(), digits.clone()),
                                );
                                if (!list_ex(is_digit, digits.clone())) {
                                    Option::<(BigInt, Option<IntTy>)>::None
                                } else {
                                    if (crate::Bytes::text_equal(
                                        suffix.clone(),
                                        identity::<List<u8>>(List::nil()),
                                    )) {
                                        Option::Some((int_of_nat(n.clone()), Option::<IntTy>::None))
                                    } else {
                                        crate::runtime::Option::map_option_borrowed(
                                            ({
                                                let n_cap = n.clone();
                                                Rc::new(
                                                    move |t: IntTy| -> (BigInt, Option<IntTy>) {
                                                        (int_of_nat(n_cap.clone()), Option::Some(t))
                                                    },
                                                )
                                            })
                                                as Rc<dyn Fn(IntTy) -> (BigInt, Option<IntTy>)>,
                                            &map_of(int_types(), suffix.clone()),
                                        )
                                    }
                                }
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                    _ => panic!("non-exhaustive match"),
                },
                _ => panic!("non-exhaustive match"),
            },
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn continuation_space(c: u8) -> bool {
    member(identity::<List<u8>>(List::literal(b" \t\n\r")), c)
}

pub fn utf8_chars(n: BigInt) -> List<u8> {
    if (n.clone()
        < (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[128]).clone()) {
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
            char_of_nat(n),
            identity::<List<u8>>(List::nil()),
        ))
    } else {
        {
            let cont = ({
                let n_cap = n.clone();
                Rc::new(move |shift: BigInt| -> u8 {
                    char_of_nat(
                        (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[128])
                            .clone())
                        {
                            k => {
                                if (k <= BigInt::ZERO) {
                                    BigInt::ZERO
                                } else {
                                    k
                                }
                            }
                        }) + modulo_nat(
                            divide_nat(
                                n_cap.clone(),
                                power(
                                    match (num_bigint::BigInt::from_bytes_be(
                                        num_bigint::Sign::Plus,
                                        &[64],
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
                                    shift,
                                ),
                            ),
                            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[64])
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
                    )
                })
            }) as Rc<dyn Fn(BigInt) -> u8>;
            if (n.clone()
                < (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[8, 0])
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
                    char_of_nat(
                        (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[192])
                            .clone())
                        {
                            k => {
                                if (k <= BigInt::ZERO) {
                                    BigInt::ZERO
                                } else {
                                    k
                                }
                            }
                        }) + divide_nat(
                            n,
                            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[64])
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
                        (*cont)(BigInt::ZERO),
                        identity::<List<u8>>(List::nil()),
                    )),
                ))
            } else {
                if (n.clone()
                    < (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[1, 0, 0])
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
                        char_of_nat(
                            (match (num_bigint::BigInt::from_bytes_be(
                                num_bigint::Sign::Plus,
                                &[224],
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
                            }) + divide_nat(
                                n,
                                match (num_bigint::BigInt::from_bytes_be(
                                    num_bigint::Sign::Plus,
                                    &[16, 0],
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
                            (*cont)(<BigInt as One>::one()),
                            identity::<List<u8>>(List::cons(
                                (*cont)(BigInt::ZERO),
                                identity::<List<u8>>(List::nil()),
                            )),
                        )),
                    ))
                } else {
                    identity::<List<u8>>(List::cons(
                        char_of_nat(
                            (match (num_bigint::BigInt::from_bytes_be(
                                num_bigint::Sign::Plus,
                                &[240],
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
                            }) + divide_nat(
                                n,
                                match (num_bigint::BigInt::from_bytes_be(
                                    num_bigint::Sign::Plus,
                                    &[4, 0, 0],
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
                            (*cont)(
                                match (num_bigint::BigInt::from_bytes_be(
                                    num_bigint::Sign::Plus,
                                    &[2],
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
                            identity::<List<u8>>(List::cons(
                                (*cont)(<BigInt as One>::one()),
                                identity::<List<u8>>(List::cons(
                                    (*cont)(BigInt::ZERO),
                                    identity::<List<u8>>(List::nil()),
                                )),
                            )),
                        )),
                    ))
                }
            }
        }
    }
}

pub fn escaped_chars(fuel: BigInt, bytes: bool, text: List<u8>) -> Option<List<u8>> {
    if (fuel.clone() == BigInt::ZERO) {
        if (crate::Bytes::text_equal(text.clone(), identity::<List<u8>>(List::nil()))) {
            Option::Some(identity::<List<u8>>(List::nil()))
        } else {
            Option::<List<u8>>::None
        }
    } else {
        match (crate::Bytes::uncons(text.clone())) {
            Option::<(u8, List<u8>)>::None => Option::Some(identity::<List<u8>>(List::nil())),
            Option::Some((y, ys)) => {
                if (y != b'\\') {
                    crate::runtime::Option::map_option_borrowed(
                        ({
                            Rc::new(move |a: List<u8>| -> List<u8> {
                                identity::<List<u8>>(List::cons(y, a.clone()))
                            })
                        }) as Rc<dyn Fn(List<u8>) -> List<u8>>,
                        &escaped_chars(
                            match ((fuel, <BigInt as One>::one().clone())) {
                                (m, n) => {
                                    if (m <= n) {
                                        BigInt::ZERO
                                    } else {
                                        m - n
                                    }
                                }
                            },
                            bytes,
                            ys.clone(),
                        ),
                    )
                } else {
                    bind(
                        lx_escape(bytes, b'"', ys.clone()),
                        ({
                            Rc::new(move |a: (List<u8>, List<u8>)| -> Option<List<u8>> {
                                {
                                    let (part, tail) = a.clone();
                                    match (crate::Bytes::uncons(part.clone())) {
                      Option::<(u8, List<u8>)>::None => {
                        let value = foldl(Rc::new(move |n: BigInt, d: u8| -> BigInt {
                              (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                    &[16]).clone()) {
                                  k => if (k <= BigInt::ZERO) {
                                    BigInt::ZERO
                                  } else {
                                    k
                                  }
                                }) * n.clone() + lx_hex_value(d)
                            }) as Rc<dyn Fn(BigInt, u8) -> BigInt>, BigInt::ZERO,
                          filter(Rc::new(move |aa: u8| -> bool {
                                lx_hex(aa)
                              }) as Rc<dyn Fn(u8) -> bool>, part.clone()));
                        crate::runtime::Option::map_option_borrowed(({
                              let value_cap = value.clone();
                              Rc::new(move |aa: List<u8>| -> List<u8> {
                                  append(utf8_chars(value_cap.clone()), aa.clone())
                                })
                            }) as Rc<dyn Fn(List<u8>) -> List<u8>>, &escaped_chars(match ((fuel.clone(),
                                <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, bytes, tail.clone()))
                      }, Option::Some((ya, ysa)) => match (crate::Bytes::uncons(ysa.clone())) {
                        Option::<(u8, List<u8>)>::None => if (ya == b'\n') {
                          escaped_chars(match ((fuel.clone(), <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, bytes, crate::runtime::Product_Type::snd_borrowed(&identity::<(List<u8>,
                                List<u8>)>(crate::Bytes::byte_span(Rc::new(move |aa: u8| -> bool {
                                      continuation_space(aa)
                                    }) as Rc<dyn Fn(u8) -> bool>, tail.clone()))))
                        } else {
                          crate::runtime::Option::bind_borrowed(&map_of(identity::<List<(u8,
                                u8)>>(List::cons((b'n', b'\n'), identity::<List<(u8,
                                    u8)>>(List::cons((b'r', b'\r'), identity::<List<(u8,
                                        u8)>>(List::cons((b't', b'\t'), identity::<List<(u8,
                                            u8)>>(List::cons((b'0', b'\0'), identity::<List<(u8,
                                            u8)>>(List::cons((b'\'', b'\''), identity::<List<(u8,
                                            u8)>>(List::cons((b'"', b'"'), identity::<List<(u8, u8)>>(List::cons((b'\\',
                                            b'\\'), identity::<List<(u8, u8)>>(List::nil()))))))))))))))),
                              ya), ({
                                let tail_cap = tail.clone();
                                let bytes_capa = bytes;
                                let fuel_capa = fuel.clone();
                                Rc::new(move |value: u8| -> Option<List<u8>> {
                                    crate::runtime::Option::map_option_borrowed(({
                                          Rc::new(move |aa: List<u8>| -> List<u8> {
                                            identity::<List<u8>>(List::cons(value, aa.clone()))
                                            })
                                        }) as Rc<dyn Fn(List<u8>) -> List<u8>>, &escaped_chars(match ((fuel_capa.clone(),
                                            <BigInt as One>::one().clone())) {
                                          (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                          } else {
                                            m - n
                                          }
                                        }, bytes_capa, tail_cap.clone()))
                                  })
                              }) as Rc<dyn Fn(u8) -> Option<List<u8>>>)
                        }, Option::Some((yb, ysb)) => match (crate::Bytes::uncons(ysb.clone())) {
                          Option::<(u8, List<u8>)>::None => escaped_chars(match ((fuel.clone(),
                                <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, bytes, crate::runtime::Product_Type::snd_borrowed(&identity::<(List<u8>,
                                List<u8>)>(crate::Bytes::byte_span(Rc::new(move |aa: u8| -> bool {
                                      continuation_space(aa)
                                    }) as Rc<dyn Fn(u8) -> bool>, tail.clone())))), Option::Some((yaa,
                              ysc)) => match (crate::Bytes::uncons(ysc.clone())) {
                            Option::<(u8, List<u8>)>::None => crate::runtime::Option::map_option_borrowed(({
                                  Rc::new(move |aa: List<u8>| -> List<u8> {
                                      identity::<List<u8>>(List::cons(char_of_nat((match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                            &[16]).clone()) {
                                            k => if (k <= BigInt::ZERO) {
                                            BigInt::ZERO
                                            } else {
                                            k
                                            }
                                            }) * lx_hex_value(yb) + lx_hex_value(yaa)), aa.clone()))
                                    })
                                }) as Rc<dyn Fn(List<u8>) -> List<u8>>, &escaped_chars(match ((fuel.clone(),
                                    <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, bytes, tail.clone())), Option::Some((_, _)) => {
                              let value = foldl(Rc::new(move |n: BigInt, d: u8| -> BigInt {
                                    (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                                          &[16]).clone()) {
                                        k => if (k <= BigInt::ZERO) {
                                          BigInt::ZERO
                                        } else {
                                          k
                                        }
                                      }) * n.clone() + lx_hex_value(d)
                                  }) as Rc<dyn Fn(BigInt, u8) -> BigInt>, BigInt::ZERO,
                                filter(Rc::new(move |aa: u8| -> bool {
                                      lx_hex(aa)
                                    }) as Rc<dyn Fn(u8) -> bool>, part.clone()));
                              crate::runtime::Option::map_option_borrowed(({
                                    let value_cap = value.clone();
                                    Rc::new(move |aa: List<u8>| -> List<u8> {
                                        append(utf8_chars(value_cap.clone()), aa.clone())
                                      })
                                  }) as Rc<dyn Fn(List<u8>) -> List<u8>>, &escaped_chars(match ((fuel.clone(),
                                      <BigInt as One>::one().clone())) {
                                    (m, n) => if (m <= n) {
                                      BigInt::ZERO
                                    } else {
                                      m - n
                                    }
                                  }, bytes, tail.clone()))
                            }, _ => panic!("non-exhaustive match")
                          }, _ => panic!("non-exhaustive match")
                        }, _ => panic!("non-exhaustive match")
                      }, _ => panic!("non-exhaustive match")
                    }
                                }
                            })
                        })
                            as Rc<dyn Fn((List<u8>, List<u8>)) -> Option<List<u8>>>,
                    )
                }
            }
            _ => panic!("non-exhaustive match"),
        }
    }
}

pub fn utf8_scalar(text: List<u8>) -> Option<BigInt> {
    match (crate::Bytes::uncons(mapa(
        Rc::new(move |a: u8| -> BigInt { nat_of_char(a) }) as Rc<dyn Fn(u8) -> BigInt>,
        text.clone(),
    ))) {
        Option::<(BigInt, List<BigInt>)>::None => Option::<BigInt>::None,
        Option::Some((y, ys)) => match (if (y.clone()
            < (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[128]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            })) {
            (BigInt::ZERO, (y.clone(), BigInt::ZERO))
        } else {
            if ((match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[192]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            }) <= y.clone()
                && y.clone()
                    < (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[224])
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
                (
                    <BigInt as One>::one(),
                    (
                        match ((
                            y.clone().clone(),
                            (match (num_bigint::BigInt::from_bytes_be(
                                num_bigint::Sign::Plus,
                                &[192],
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
                            .clone(),
                        )) {
                            (m, n) => {
                                if (m <= n) {
                                    BigInt::ZERO
                                } else {
                                    m - n
                                }
                            }
                        },
                        match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[128])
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
                )
            } else {
                if ((match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[224])
                    .clone())
                {
                    k => {
                        if (k <= BigInt::ZERO) {
                            BigInt::ZERO
                        } else {
                            k
                        }
                    }
                }) <= y.clone()
                    && y.clone()
                        < (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[240])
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
                    (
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
                        (
                            match ((
                                y.clone().clone(),
                                (match (num_bigint::BigInt::from_bytes_be(
                                    num_bigint::Sign::Plus,
                                    &[224],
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
                                .clone(),
                            )) {
                                (m, n) => {
                                    if (m <= n) {
                                        BigInt::ZERO
                                    } else {
                                        m - n
                                    }
                                }
                            },
                            match (num_bigint::BigInt::from_bytes_be(
                                num_bigint::Sign::Plus,
                                &[8, 0],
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
                    )
                } else {
                    if ((match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[240])
                        .clone())
                    {
                        k => {
                            if (k <= BigInt::ZERO) {
                                BigInt::ZERO
                            } else {
                                k
                            }
                        }
                    }) <= y.clone()
                        && y.clone()
                            < (match (num_bigint::BigInt::from_bytes_be(
                                num_bigint::Sign::Plus,
                                &[248],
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
                        (
                            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[3])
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
                            (
                                match ((
                                    y.clone().clone(),
                                    (match (num_bigint::BigInt::from_bytes_be(
                                        num_bigint::Sign::Plus,
                                        &[240],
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
                                    .clone(),
                                )) {
                                    (m, n) => {
                                        if (m <= n) {
                                            BigInt::ZERO
                                        } else {
                                            m - n
                                        }
                                    }
                                },
                                match (num_bigint::BigInt::from_bytes_be(
                                    num_bigint::Sign::Plus,
                                    &[1, 0, 0],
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
                        )
                    } else {
                        (
                            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[4])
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
                            (
                                BigInt::ZERO,
                                match (num_bigint::BigInt::from_bytes_be(
                                    num_bigint::Sign::Plus,
                                    &[17, 0, 0],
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
                        )
                    }
                }
            }
        }) {
            (remaining, (initial, minimum)) => {
                let value = foldl(
                    Rc::new(move |n: BigInt, b: BigInt| -> BigInt {
                        (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[64])
                            .clone())
                        {
                            k => {
                                if (k <= BigInt::ZERO) {
                                    BigInt::ZERO
                                } else {
                                    k
                                }
                            }
                        }) * n
                            + (match ((
                                b,
                                (match (num_bigint::BigInt::from_bytes_be(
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
                                })
                                .clone(),
                            )) {
                                (m, n) => {
                                    if (m <= n) {
                                        BigInt::ZERO
                                    } else {
                                        m - n
                                    }
                                }
                            })
                    }) as Rc<dyn Fn(BigInt, BigInt) -> BigInt>,
                    initial.clone(),
                    ys.clone(),
                );
                if (size_list(ys.clone()) == remaining.clone()
                    && (list_all(
                        Rc::new(move |b: BigInt| -> bool {
                            (match (num_bigint::BigInt::from_bytes_be(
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
                            }) <= b.clone()
                                && b.clone()
                                    < (match (num_bigint::BigInt::from_bytes_be(
                                        num_bigint::Sign::Plus,
                                        &[192],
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
                        }) as Rc<dyn Fn(BigInt) -> bool>,
                        ys.clone(),
                    ) && (minimum.clone() <= value.clone()
                        && (value.clone()
                            < (match (num_bigint::BigInt::from_bytes_be(
                                num_bigint::Sign::Plus,
                                &[17, 0, 0],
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
                            && (value.clone()
                                < (match (num_bigint::BigInt::from_bytes_be(
                                    num_bigint::Sign::Plus,
                                    &[216, 0],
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
                                || (match (num_bigint::BigInt::from_bytes_be(
                                    num_bigint::Sign::Plus,
                                    &[223, 255],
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
                                }) < value.clone())))))
                {
                    Option::Some(value.clone())
                } else {
                    Option::<BigInt>::None
                }
            }
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn string_lit(bytes: bool, text: List<u8>) -> Lit {
    (*(if (bytes) {
        Rc::new(move |a: List<u8>| -> Lit { Lit::LByteStr(a.clone()) })
            as Rc<dyn Fn(List<u8>) -> Lit>
    } else {
        Rc::new(move |a: List<u8>| -> Lit { Lit::LStr(a.clone()) }) as Rc<dyn Fn(List<u8>) -> Lit>
    }))(source_bytes(text.clone()))
}

pub fn read_literal_text(text: List<u8>) -> Option<Lit> {
    let bytes = crate::Bytes::text_equal(
        crate::runtime::Product_Type::fst_borrowed(&identity::<(List<u8>, List<u8>)>(
            crate::Bytes::text_split(<BigInt as One>::one(), text.clone()),
        )),
        identity::<List<u8>>(List::literal(b"b")),
    );
    let xs = if (bytes) {
        tl(text.clone())
    } else {
        text.clone()
    };
    match (crate::Bytes::uncons(xs.clone())) {
        Option::<(u8, List<u8>)>::None => Option::<Lit>::None,
        Option::Some((y, ys)) => {
            if (y.clone() == b'"' || y.clone() == b'\'') {
                bind(
                    escaped_chars(
                        crate::Bytes::text_length(ys.clone()),
                        bytes,
                        literal_line_endings(butlast(ys.clone())),
                    ),
                    ({
                        let bytes_cap = bytes;
                        let y_cap = y.clone();
                        Rc::new(move |chars: List<u8>| -> Option<Lit> {
                            if (y_cap.clone() == b'"') {
                                Option::Some(string_lit(bytes_cap, chars.clone()))
                            } else {
                                if (bytes_cap) {
                                    match (crate::Bytes::uncons(chars.clone())) {
                                        Option::<(u8, List<u8>)>::None => Option::<Lit>::None,
                                        Option::Some((ya, ysa)) => {
                                            match (crate::Bytes::uncons(ysa.clone())) {
                                                Option::<(u8, List<u8>)>::None => {
                                                    Option::Some(Lit::LByte(ya))
                                                }
                                                Option::Some((_, _)) => Option::<Lit>::None,
                                                _ => panic!("non-exhaustive match"),
                                            }
                                        }
                                        _ => panic!("non-exhaustive match"),
                                    }
                                } else {
                                    crate::runtime::Option::map_option_borrowed(
                                        Rc::new(move |a: BigInt| -> Lit { Lit::LChar(a.clone()) })
                                            as Rc<dyn Fn(BigInt) -> Lit>,
                                        &utf8_scalar(chars.clone()),
                                    )
                                }
                            }
                        })
                    }) as Rc<dyn Fn(List<u8>) -> Option<Lit>>,
                )
            } else {
                if (y.clone() == b'r') {
                    match (identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
                        Rc::new(move |a: u8| -> bool { b'#' == a }) as Rc<dyn Fn(u8) -> bool>,
                        ys.clone(),
                    ))) {
                        (hashes, contents) => {
                            if (lx_starts(
                                Rc::new(move |a: u8| -> bool { b'"' == a })
                                    as Rc<dyn Fn(u8) -> bool>,
                                contents.clone(),
                            )) {
                                Option::Some(string_lit(
                                    bytes,
                                    literal_line_endings(
                                        crate::runtime::Product_Type::fst_borrowed(&identity::<(
                                            List<u8>,
                                            List<u8>,
                                        )>(
                                            crate::Bytes::text_split(
                                                match ((
                                                    ({
                                                        let (m, n) = (
                                                            crate::Bytes::text_length(
                                                                contents.clone(),
                                                            )
                                                            .clone(),
                                                            crate::Bytes::text_length(
                                                                hashes.clone(),
                                                            )
                                                            .clone(),
                                                        );
                                                        if (m <= n) { BigInt::ZERO } else { m - n }
                                                    })
                                                    .clone(),
                                                    (match (num_bigint::BigInt::from_bytes_be(
                                                        num_bigint::Sign::Plus,
                                                        &[2],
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
                                                    .clone(),
                                                )) {
                                                    (m, n) => {
                                                        if (m <= n) {
                                                            BigInt::ZERO
                                                        } else {
                                                            m - n
                                                        }
                                                    }
                                                },
                                                tl(contents.clone()),
                                            ),
                                        )),
                                    ),
                                ))
                            } else {
                                Option::<Lit>::None
                            }
                        }
                        _ => panic!("non-exhaustive match"),
                    }
                } else {
                    crate::runtime::Option::map_option_borrowed(
                        Rc::new(move |a: (BigInt, Option<IntTy>)| -> Lit {
                            {
                                let (aa, b) = a;
                                Lit::LInt(aa.clone(), b.clone())
                            }
                        }) as Rc<dyn Fn((BigInt, Option<IntTy>)) -> Lit>,
                        &decode_integer(text.clone()),
                    )
                }
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_lit(tok: Lexeme) -> Option<Lit> {
    match (tok.clone()) {
        Lexeme::Atom(LexKind::NameTok, s) => {
            if (crate::Bytes::text_equal(s.clone(), identity::<List<u8>>(List::literal(b"true")))) {
                Option::Some(Lit::LBool(true))
            } else {
                if (crate::Bytes::text_equal(
                    s.clone(),
                    identity::<List<u8>>(List::literal(b"false")),
                )) {
                    Option::Some(Lit::LBool(false))
                } else {
                    Option::<Lit>::None
                }
            }
        }
        Lexeme::Atom(LexKind::LiteralTok, s) => read_literal_text(s.clone()),
        Lexeme::Atom(LexKind::PunctTok, _) => Option::<Lit>::None,
        Lexeme::Atom(LexKind::CommentTok, _) => Option::<Lit>::None,
        Lexeme::Group(Delim::Round, p0) => {
            let list = *p0;
            match (crate::Bytes::uncons(list.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(Lit::LUnit),
                Option::Some((_, _)) => Option::<Lit>::None,
                _ => panic!("non-exhaustive match"),
            }
        }
        Lexeme::Group(Delim::Square, _) => Option::<Lit>::None,
        Lexeme::Group(Delim::Curly, _) => Option::<Lit>::None,
    }
}

pub fn take_mut(xa: List<Lexeme>) -> (Mut, List<Lexeme>) {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => {
            (Mut::Shared, identity::<List<Lexeme>>(List::nil()))
        }
        Option::Some((Lexeme::Atom(LexKind::NameTok, x2a), ys)) => {
            if (crate::Bytes::text_equal(x2a.clone(), identity::<List<u8>>(List::literal(b"mut"))))
            {
                (Mut::Mut, ys.clone())
            } else {
                (
                    Mut::Shared,
                    identity::<List<Lexeme>>(List::cons(
                        Lexeme::Atom(LexKind::NameTok, x2a.clone()),
                        ys.clone(),
                    )),
                )
            }
        }
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, x2a), ys)) => (
            Mut::Shared,
            identity::<List<Lexeme>>(List::cons(
                Lexeme::Atom(LexKind::LiteralTok, x2a.clone()),
                ys.clone(),
            )),
        ),
        Option::Some((Lexeme::Atom(LexKind::PunctTok, x2a), ys)) => (
            Mut::Shared,
            identity::<List<Lexeme>>(List::cons(
                Lexeme::Atom(LexKind::PunctTok, x2a.clone()),
                ys.clone(),
            )),
        ),
        Option::Some((Lexeme::Atom(LexKind::CommentTok, x2a), ys)) => (
            Mut::Shared,
            identity::<List<Lexeme>>(List::cons(
                Lexeme::Atom(LexKind::CommentTok, x2a.clone()),
                ys.clone(),
            )),
        ),
        Option::Some((Lexeme::Group(x3a, p0), ys)) => {
            let x2ea = *p0;
            (
                Mut::Shared,
                identity::<List<Lexeme>>(List::cons(
                    Lexeme::Group(x3a, Box::new(x2ea.clone())),
                    ys.clone(),
                )),
            )
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn ty_ident(s: List<u8>) -> bool {
    !crate::Bytes::text_equal(s.clone(), identity::<List<u8>>(List::nil())) && (!member(identity::<List<List<u8>>>(
        List::cons(identity::<List<u8>>(List::literal(b"_")),
          identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"r#_")),
              identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"r#self")),
                  identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"r#Self")),
                      identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"r#super")),
                          identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"r#crate")),
                              identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"as")),
                                  identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"async")),
                                      identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"await")),
                                          identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"break")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"const")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"continue")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"dyn")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"else")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"enum")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"extern")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"false")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"fn")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"for")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"if")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"impl")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"in")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"let")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"loop")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"match")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"mod")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"move")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"mut")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"pub")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"ref")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"return")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"static")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"struct")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"trait")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"true")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"type")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"unsafe")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"use")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"where")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"while")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"abstract")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"become")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"box")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"do")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"final")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"gen")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"macro")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"override")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"priv")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"try")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"typeof")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"unsized")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"virtual")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"yield")),
                                            identity::<List<List<u8>>>(List::nil()))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))),
      s.clone()) && !(hd(s.clone()) == b'\''))
}

pub fn decl_name(n: List<u8>) -> bool {
    ty_ident(n.clone())
        && !member(
            identity::<List<List<u8>>>(List::cons(
                identity::<List<u8>>(List::literal(b"self")),
                identity::<List<List<u8>>>(List::cons(
                    identity::<List<u8>>(List::literal(b"Self")),
                    identity::<List<List<u8>>>(List::cons(
                        identity::<List<u8>>(List::literal(b"crate")),
                        identity::<List<List<u8>>>(List::cons(
                            identity::<List<u8>>(List::literal(b"super")),
                            identity::<List<List<u8>>>(List::nil()),
                        )),
                    )),
                )),
            )),
            n.clone(),
        )
}

pub fn qualified_type(names: List<List<u8>>, path: List<u64>, args: List<Ty>) -> Ty {
    match (crate::Bytes::uncons(args.clone())) {
        Option::<(Ty, List<Ty>)>::None => Ty::TyAdt(
            PathRef::PathRef(path.clone(), Option::<List<u64>>::None),
            Box::new(args.clone()),
        ),
        Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
            Option::<(Ty, List<Ty>)>::None => {
                let segments = if (<List<List<u8>> as Equal>::equal(
                    take(<BigInt as One>::one(), names.clone()),
                    identity::<List<List<u8>>>(List::cons(
                        identity::<List<u8>>(List::nil()),
                        identity::<List<List<u8>>>(List::nil()),
                    )),
                )) {
                    tl(names.clone())
                } else {
                    names.clone()
                };
                if (<List<List<u8>> as Equal>::equal(
                    segments.clone(),
                    identity::<List<List<u8>>>(List::cons(
                        identity::<List<u8>>(List::literal(b"std")),
                        identity::<List<List<u8>>>(List::cons(
                            identity::<List<u8>>(List::literal(b"boxed")),
                            identity::<List<List<u8>>>(List::cons(
                                identity::<List<u8>>(List::literal(b"Box")),
                                identity::<List<List<u8>>>(List::nil()),
                            )),
                        )),
                    )),
                )) {
                    Ty::TyContainer(path.clone(), ContainerKind::CBox, Box::new(y.clone()))
                } else {
                    if (<List<List<u8>> as Equal>::equal(
                        segments.clone(),
                        identity::<List<List<u8>>>(List::cons(
                            identity::<List<u8>>(List::literal(b"std")),
                            identity::<List<List<u8>>>(List::cons(
                                identity::<List<u8>>(List::literal(b"rc")),
                                identity::<List<List<u8>>>(List::cons(
                                    identity::<List<u8>>(List::literal(b"Rc")),
                                    identity::<List<List<u8>>>(List::nil()),
                                )),
                            )),
                        )),
                    )) {
                        Ty::TyContainer(path.clone(), ContainerKind::CRc, Box::new(y.clone()))
                    } else {
                        if (<List<List<u8>> as Equal>::equal(
                            segments.clone(),
                            identity::<List<List<u8>>>(List::cons(
                                identity::<List<u8>>(List::literal(b"std")),
                                identity::<List<List<u8>>>(List::cons(
                                    identity::<List<u8>>(List::literal(b"marker")),
                                    identity::<List<List<u8>>>(List::cons(
                                        identity::<List<u8>>(List::literal(b"PhantomData")),
                                        identity::<List<List<u8>>>(List::nil()),
                                    )),
                                )),
                            )),
                        )) {
                            Ty::TyContainer(
                                path.clone(),
                                ContainerKind::CPhantom,
                                Box::new(y.clone()),
                            )
                        } else {
                            Ty::TyAdt(
                                PathRef::PathRef(path.clone(), Option::<List<u64>>::None),
                                Box::new(args.clone()),
                            )
                        }
                    }
                }
            }
            Option::Some((_, _)) => Ty::TyAdt(
                PathRef::PathRef(path.clone(), Option::<List<u64>>::None),
                Box::new(args.clone()),
            ),
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn path_names(tab: Symtab, ns: List<u64>) -> List<List<u8>> {
    mapa(
        ({
            let tab_cap = tab.clone();
            Rc::new(move |n: u64| -> List<u8> {
                source_chars(match (spelling(tab_cap.clone(), n)) {
                    Option::<List<u8>>::None => identity::<List<u8>>(List::nil()),
                    Option::Some(a) => id(a.clone()),
                    _ => panic!("non-exhaustive match"),
                })
            })
        }) as Rc<dyn Fn(u64) -> List<u8>>,
        ns.clone(),
    )
}

pub fn named_type(s: List<u8>, path: List<u64>, args: List<Ty>) -> Ty {
    match (crate::Bytes::uncons(args.clone())) {
        Option::<(Ty, List<Ty>)>::None => {
            if (crate::Bytes::text_equal(s.clone(), identity::<List<u8>>(List::literal(b"bool")))) {
                Ty::TyBool
            } else {
                if (crate::Bytes::text_equal(
                    s.clone(),
                    identity::<List<u8>>(List::literal(b"Self")),
                )) {
                    Ty::TySelf
                } else {
                    if (crate::Bytes::text_equal(
                        s.clone(),
                        identity::<List<u8>>(List::literal(b"BigInt")),
                    )) {
                        Ty::TyBigInt
                    } else {
                        if (crate::Bytes::text_equal(
                            s.clone(),
                            identity::<List<u8>>(List::literal(b"str")),
                        )) {
                            Ty::TyStr
                        } else {
                            match (map_of(int_types(), s.clone())) {
                                Option::<IntTy>::None => Ty::TyAdt(
                                    PathRef::PathRef(path.clone(), Option::<List<u64>>::None),
                                    Box::new(identity::<List<Ty>>(List::nil())),
                                ),
                                Option::Some(a) => Ty::TyInt(a),
                                _ => panic!("non-exhaustive match"),
                            }
                        }
                    }
                }
            }
        }
        Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
            Option::<(Ty, List<Ty>)>::None => {
                if (crate::Bytes::text_equal(
                    s.clone(),
                    identity::<List<u8>>(List::literal(b"Box")),
                )) {
                    Ty::TyContainer(path.clone(), ContainerKind::CBox, Box::new(y.clone()))
                } else {
                    if (crate::Bytes::text_equal(
                        s.clone(),
                        identity::<List<u8>>(List::literal(b"Rc")),
                    )) {
                        Ty::TyContainer(path.clone(), ContainerKind::CRc, Box::new(y.clone()))
                    } else {
                        if (crate::Bytes::text_equal(
                            s.clone(),
                            identity::<List<u8>>(List::literal(b"PhantomData")),
                        )) {
                            Ty::TyContainer(
                                path.clone(),
                                ContainerKind::CPhantom,
                                Box::new(y.clone()),
                            )
                        } else {
                            Ty::TyAdt(
                                PathRef::PathRef(path.clone(), Option::<List<u64>>::None),
                                Box::new(identity::<List<Ty>>(List::cons(
                                    y.clone(),
                                    identity::<List<Ty>>(List::nil()),
                                ))),
                            )
                        }
                    }
                }
            }
            Option::Some((_, _)) => Ty::TyAdt(
                PathRef::PathRef(path.clone(), Option::<List<u64>>::None),
                Box::new(args.clone()),
            ),
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn path_type(tab: Symtab, path: List<u64>, args: List<Ty>) -> Ty {
    let names = path_names(tab.clone(), path.clone());
    match (crate::Bytes::uncons(names.clone())) {
        Option::<(List<u8>, List<List<u8>>)>::None => {
            qualified_type(names.clone(), path.clone(), args.clone())
        }
        Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
            Option::<(List<u8>, List<List<u8>>)>::None => {
                named_type(y.clone(), path.clone(), args.clone())
            }
            Option::Some((_, _)) => qualified_type(names.clone(), path.clone(), args.clone()),
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn path_segments(x1pa: Symtab, xa: List<Lexeme>) -> Option<(List<u64>, List<Lexeme>)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => Option::<(List<u64>, List<Lexeme>)>::None,
        Option::Some((Lexeme::Atom(LexKind::NameTok, x5a), ys)) => {
            match (crate::Bytes::uncons(ys.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => {
                    crate::runtime::Option::map_option_borrowed(
                        Rc::new(move |n: u64| -> (List<u64>, List<Lexeme>) {
                            (
                                identity::<List<u64>>(List::cons(
                                    n,
                                    identity::<List<u64>>(List::nil()),
                                )),
                                identity::<List<Lexeme>>(List::nil()),
                            )
                        }) as Rc<dyn Fn(u64) -> (List<u64>, List<Lexeme>)>,
                        &(if (ty_ident(x5a.clone())) {
                            symbol(x1pa.clone(), x5a.clone())
                        } else {
                            Option::<u64>::None
                        }),
                    )
                }
                Option::Some((Lexeme::Atom(LexKind::NameTok, x4a), ysa)) => {
                    crate::runtime::Option::map_option_borrowed(
                        ({
                            let ys_cap = ysa.clone();
                            let x4a_cap = x4a.clone();
                            Rc::new(move |n: u64| -> (List<u64>, List<Lexeme>) {
                                (
                                    identity::<List<u64>>(List::cons(
                                        n,
                                        identity::<List<u64>>(List::nil()),
                                    )),
                                    identity::<List<Lexeme>>(List::cons(
                                        Lexeme::Atom(LexKind::NameTok, x4a_cap.clone()),
                                        ys_cap.clone(),
                                    )),
                                )
                            })
                        }) as Rc<dyn Fn(u64) -> (List<u64>, List<Lexeme>)>,
                        &(if (ty_ident(x5a.clone())) {
                            symbol(x1pa.clone(), x5a.clone())
                        } else {
                            Option::<u64>::None
                        }),
                    )
                }
                Option::Some((Lexeme::Atom(LexKind::LiteralTok, x4a), ysa)) => {
                    crate::runtime::Option::map_option_borrowed(
                        ({
                            let ys_cap = ysa.clone();
                            let x4a_cap = x4a.clone();
                            Rc::new(move |n: u64| -> (List<u64>, List<Lexeme>) {
                                (
                                    identity::<List<u64>>(List::cons(
                                        n,
                                        identity::<List<u64>>(List::nil()),
                                    )),
                                    identity::<List<Lexeme>>(List::cons(
                                        Lexeme::Atom(LexKind::LiteralTok, x4a_cap.clone()),
                                        ys_cap.clone(),
                                    )),
                                )
                            })
                        }) as Rc<dyn Fn(u64) -> (List<u64>, List<Lexeme>)>,
                        &(if (ty_ident(x5a.clone())) {
                            symbol(x1pa.clone(), x5a.clone())
                        } else {
                            Option::<u64>::None
                        }),
                    )
                }
                Option::Some((Lexeme::Atom(LexKind::PunctTok, x4a), ysa)) => {
                    match (crate::Bytes::uncons(ysa.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => {
                            crate::runtime::Option::map_option_borrowed(
                                ({
                                    let x4a_cap = x4a.clone();
                                    Rc::new(move |n: u64| -> (List<u64>, List<Lexeme>) {
                                        (
                                            identity::<List<u64>>(List::cons(
                                                n,
                                                identity::<List<u64>>(List::nil()),
                                            )),
                                            identity::<List<Lexeme>>(List::cons(
                                                Lexeme::Atom(LexKind::PunctTok, x4a_cap.clone()),
                                                identity::<List<Lexeme>>(List::nil()),
                                            )),
                                        )
                                    })
                                })
                                    as Rc<dyn Fn(u64) -> (List<u64>, List<Lexeme>)>,
                                &(if (ty_ident(x5a.clone())) {
                                    symbol(x1pa.clone(), x5a.clone())
                                } else {
                                    Option::<u64>::None
                                }),
                            )
                        }
                        Option::Some((Lexeme::Atom(LexKind::NameTok, x3a), ysb)) => {
                            if (crate::Bytes::text_equal(
                                x4a.clone(),
                                identity::<List<u8>>(List::literal(b"::")),
                            )) {
                                bind(
                                    if (ty_ident(x5a.clone())) {
                                        symbol(x1pa.clone(), x5a.clone())
                                    } else {
                                        Option::<u64>::None
                                    },
                                    ({
                                        let ys_cap = ysb.clone();
                                        let x3a_cap = x3a.clone();
                                        let x1pa_cap = x1pa.clone();
                                        Rc::new(
                                            move |n: u64| -> Option<(List<u64>, List<Lexeme>)> {
                                                crate::runtime::Option::bind_borrowed(
                                                    &path_segments(
                                                        x1pa_cap.clone(),
                                                        identity::<List<Lexeme>>(List::cons(
                                                            Lexeme::Atom(
                                                                LexKind::NameTok,
                                                                x3a_cap.clone(),
                                                            ),
                                                            ys_cap.clone(),
                                                        )),
                                                    ),
                                                    ({
                                                        Rc::new(move |a: (List<u64>, List<Lexeme>)| -> Option<(List<u64>,
                              List<Lexeme>)> {
                              {
                                let (ns, rest) = a.clone();
                                Option::Some((identity::<List<u64>>(List::cons(n, ns.clone())),
                                    rest.clone()))
                              }
                            })
                                                    })
                                                        as Rc<
                                                            dyn Fn(
                                                                (List<u64>, List<Lexeme>),
                                                            )
                                                                -> Option<(
                                                                List<u64>,
                                                                List<Lexeme>,
                                                            )>,
                                                        >,
                                                )
                                            },
                                        )
                                    })
                                        as Rc<dyn Fn(u64) -> Option<(List<u64>, List<Lexeme>)>>,
                                )
                            } else {
                                crate::runtime::Option::map_option_borrowed(
                                    ({
                                        let ys_cap = ysb.clone();
                                        let x3a_cap = x3a.clone();
                                        let x4a_cap = x4a.clone();
                                        Rc::new(move |n: u64| -> (List<u64>, List<Lexeme>) {
                                            (
                                                identity::<List<u64>>(List::cons(
                                                    n,
                                                    identity::<List<u64>>(List::nil()),
                                                )),
                                                identity::<List<Lexeme>>(List::cons(
                                                    Lexeme::Atom(
                                                        LexKind::PunctTok,
                                                        x4a_cap.clone(),
                                                    ),
                                                    identity::<List<Lexeme>>(List::cons(
                                                        Lexeme::Atom(
                                                            LexKind::NameTok,
                                                            x3a_cap.clone(),
                                                        ),
                                                        ys_cap.clone(),
                                                    )),
                                                )),
                                            )
                                        })
                                    })
                                        as Rc<dyn Fn(u64) -> (List<u64>, List<Lexeme>)>,
                                    &(if (ty_ident(x5a.clone())) {
                                        symbol(x1pa.clone(), x5a.clone())
                                    } else {
                                        Option::<u64>::None
                                    }),
                                )
                            }
                        }
                        Option::Some((Lexeme::Atom(LexKind::LiteralTok, x3a), ysb)) => {
                            crate::runtime::Option::map_option_borrowed(
                                ({
                                    let ys_cap = ysb.clone();
                                    let x3a_cap = x3a.clone();
                                    let x4a_cap = x4a.clone();
                                    Rc::new(move |n: u64| -> (List<u64>, List<Lexeme>) {
                                        (
                                            identity::<List<u64>>(List::cons(
                                                n,
                                                identity::<List<u64>>(List::nil()),
                                            )),
                                            identity::<List<Lexeme>>(List::cons(
                                                Lexeme::Atom(LexKind::PunctTok, x4a_cap.clone()),
                                                identity::<List<Lexeme>>(List::cons(
                                                    Lexeme::Atom(
                                                        LexKind::LiteralTok,
                                                        x3a_cap.clone(),
                                                    ),
                                                    ys_cap.clone(),
                                                )),
                                            )),
                                        )
                                    })
                                })
                                    as Rc<dyn Fn(u64) -> (List<u64>, List<Lexeme>)>,
                                &(if (ty_ident(x5a.clone())) {
                                    symbol(x1pa.clone(), x5a.clone())
                                } else {
                                    Option::<u64>::None
                                }),
                            )
                        }
                        Option::Some((Lexeme::Atom(LexKind::PunctTok, x3a), ysb)) => {
                            crate::runtime::Option::map_option_borrowed(
                                ({
                                    let ys_cap = ysb.clone();
                                    let x3a_cap = x3a.clone();
                                    let x4a_cap = x4a.clone();
                                    Rc::new(move |n: u64| -> (List<u64>, List<Lexeme>) {
                                        (
                                            identity::<List<u64>>(List::cons(
                                                n,
                                                identity::<List<u64>>(List::nil()),
                                            )),
                                            identity::<List<Lexeme>>(List::cons(
                                                Lexeme::Atom(LexKind::PunctTok, x4a_cap.clone()),
                                                identity::<List<Lexeme>>(List::cons(
                                                    Lexeme::Atom(
                                                        LexKind::PunctTok,
                                                        x3a_cap.clone(),
                                                    ),
                                                    ys_cap.clone(),
                                                )),
                                            )),
                                        )
                                    })
                                })
                                    as Rc<dyn Fn(u64) -> (List<u64>, List<Lexeme>)>,
                                &(if (ty_ident(x5a.clone())) {
                                    symbol(x1pa.clone(), x5a.clone())
                                } else {
                                    Option::<u64>::None
                                }),
                            )
                        }
                        Option::Some((Lexeme::Atom(LexKind::CommentTok, x3a), ysb)) => {
                            crate::runtime::Option::map_option_borrowed(
                                ({
                                    let ys_cap = ysb.clone();
                                    let x3a_cap = x3a.clone();
                                    let x4a_cap = x4a.clone();
                                    Rc::new(move |n: u64| -> (List<u64>, List<Lexeme>) {
                                        (
                                            identity::<List<u64>>(List::cons(
                                                n,
                                                identity::<List<u64>>(List::nil()),
                                            )),
                                            identity::<List<Lexeme>>(List::cons(
                                                Lexeme::Atom(LexKind::PunctTok, x4a_cap.clone()),
                                                identity::<List<Lexeme>>(List::cons(
                                                    Lexeme::Atom(
                                                        LexKind::CommentTok,
                                                        x3a_cap.clone(),
                                                    ),
                                                    ys_cap.clone(),
                                                )),
                                            )),
                                        )
                                    })
                                })
                                    as Rc<dyn Fn(u64) -> (List<u64>, List<Lexeme>)>,
                                &(if (ty_ident(x5a.clone())) {
                                    symbol(x1pa.clone(), x5a.clone())
                                } else {
                                    Option::<u64>::None
                                }),
                            )
                        }
                        Option::Some((Lexeme::Group(x4ia, p0), ysb)) => {
                            let x3ja = *p0;
                            crate::runtime::Option::map_option_borrowed(
                                ({
                                    let ys_cap = ysb.clone();
                                    let x3ja_cap = x3ja.clone();
                                    let x4ia_cap = x4ia;
                                    let x4a_cap = x4a.clone();
                                    Rc::new(move |n: u64| -> (List<u64>, List<Lexeme>) {
                                        (
                                            identity::<List<u64>>(List::cons(
                                                n,
                                                identity::<List<u64>>(List::nil()),
                                            )),
                                            identity::<List<Lexeme>>(List::cons(
                                                Lexeme::Atom(LexKind::PunctTok, x4a_cap.clone()),
                                                identity::<List<Lexeme>>(List::cons(
                                                    Lexeme::Group(
                                                        x4ia_cap.clone(),
                                                        Box::new(x3ja_cap.clone()),
                                                    ),
                                                    ys_cap.clone(),
                                                )),
                                            )),
                                        )
                                    })
                                })
                                    as Rc<dyn Fn(u64) -> (List<u64>, List<Lexeme>)>,
                                &(if (ty_ident(x5a.clone())) {
                                    symbol(x1pa.clone(), x5a.clone())
                                } else {
                                    Option::<u64>::None
                                }),
                            )
                        }
                        _ => panic!("non-exhaustive match"),
                    }
                }
                Option::Some((Lexeme::Atom(LexKind::CommentTok, x4a), ysa)) => {
                    crate::runtime::Option::map_option_borrowed(
                        ({
                            let ys_cap = ysa.clone();
                            let x4a_cap = x4a.clone();
                            Rc::new(move |n: u64| -> (List<u64>, List<Lexeme>) {
                                (
                                    identity::<List<u64>>(List::cons(
                                        n,
                                        identity::<List<u64>>(List::nil()),
                                    )),
                                    identity::<List<Lexeme>>(List::cons(
                                        Lexeme::Atom(LexKind::CommentTok, x4a_cap.clone()),
                                        ys_cap.clone(),
                                    )),
                                )
                            })
                        }) as Rc<dyn Fn(u64) -> (List<u64>, List<Lexeme>)>,
                        &(if (ty_ident(x5a.clone())) {
                            symbol(x1pa.clone(), x5a.clone())
                        } else {
                            Option::<u64>::None
                        }),
                    )
                }
                Option::Some((Lexeme::Group(x4ea, p0), ysa)) => {
                    let x3ea = *p0;
                    crate::runtime::Option::map_option_borrowed(
                        ({
                            let ys_cap = ysa.clone();
                            let x3ea_cap = x3ea.clone();
                            Rc::new(move |n: u64| -> (List<u64>, List<Lexeme>) {
                                (
                                    identity::<List<u64>>(List::cons(
                                        n,
                                        identity::<List<u64>>(List::nil()),
                                    )),
                                    identity::<List<Lexeme>>(List::cons(
                                        Lexeme::Group(x4ea.clone(), Box::new(x3ea_cap.clone())),
                                        ys_cap.clone(),
                                    )),
                                )
                            })
                        }) as Rc<dyn Fn(u64) -> (List<u64>, List<Lexeme>)>,
                        &(if (ty_ident(x5a.clone())) {
                            symbol(x1pa.clone(), x5a.clone())
                        } else {
                            Option::<u64>::None
                        }),
                    )
                }
                _ => panic!("non-exhaustive match"),
            }
        }
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
            Option::<(List<u64>, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => {
            Option::<(List<u64>, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
            Option::<(List<u64>, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Group(_, _), _)) => Option::<(List<u64>, List<Lexeme>)>::None,
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_path(x1fa: Symtab, xa: List<Lexeme>) -> Option<(List<u64>, List<Lexeme>)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => {
            path_segments(x1fa.clone(), identity::<List<Lexeme>>(List::nil()))
        }
        Option::Some((Lexeme::Atom(LexKind::NameTok, x3a), ys)) => path_segments(
            x1fa.clone(),
            identity::<List<Lexeme>>(List::cons(
                Lexeme::Atom(LexKind::NameTok, x3a.clone()),
                ys.clone(),
            )),
        ),
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, x3a), ys)) => path_segments(
            x1fa.clone(),
            identity::<List<Lexeme>>(List::cons(
                Lexeme::Atom(LexKind::LiteralTok, x3a.clone()),
                ys.clone(),
            )),
        ),
        Option::Some((Lexeme::Atom(LexKind::PunctTok, x3a), ys)) => {
            if (crate::Bytes::text_equal(x3a.clone(), identity::<List<u8>>(List::literal(b"::")))) {
                bind(
                    symbol(x1fa.clone(), identity::<List<u8>>(List::nil())),
                    ({
                        let ys_cap = ys.clone();
                        let x1fa_cap = x1fa.clone();
                        Rc::new(move |root: u64| -> Option<(List<u64>, List<Lexeme>)> {
                            crate::runtime::Option::bind_borrowed(
                                &path_segments(x1fa_cap.clone(), ys_cap.clone()),
                                ({
                                    Rc::new(move |a: (List<u64>, List<Lexeme>)| -> Option<(List<u64>,
                          List<Lexeme>)> {
                          {
                            let (ns, rest) = a.clone();
                            Option::Some((identity::<List<u64>>(List::cons(root,
                                    ns.clone())), rest.clone()))
                          }
                        })
                                })
                                    as Rc<
                                        dyn Fn(
                                            (List<u64>, List<Lexeme>),
                                        )
                                            -> Option<(List<u64>, List<Lexeme>)>,
                                    >,
                            )
                        })
                    }) as Rc<dyn Fn(u64) -> Option<(List<u64>, List<Lexeme>)>>,
                )
            } else {
                Option::<(List<u64>, List<Lexeme>)>::None
            }
        }
        Option::Some((Lexeme::Atom(LexKind::CommentTok, x3a), ys)) => path_segments(
            x1fa.clone(),
            identity::<List<Lexeme>>(List::cons(
                Lexeme::Atom(LexKind::CommentTok, x3a.clone()),
                ys.clone(),
            )),
        ),
        Option::Some((Lexeme::Group(x4a, p0), ys)) => {
            let x3ea = *p0;
            path_segments(
                x1fa.clone(),
                identity::<List<Lexeme>>(List::cons(
                    Lexeme::Group(x4a, Box::new(x3ea.clone())),
                    ys.clone(),
                )),
            )
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn ty_take_angles(
    x1ca: BigInt,
    x2ca: List<Lexeme>,
    xa: List<Lexeme>,
) -> Option<(List<Lexeme>, List<Lexeme>)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => Option::<(List<Lexeme>, List<Lexeme>)>::None,
        Option::Some((y, ys)) => {
            let (a, b) = crate::parser::ty_angle_delta_borrowed(&y.clone());
            if (x1ca.clone() < b.clone()) {
                Option::Some((
                    append(
                        rev(x2ca.clone()),
                        replicate(
                            x1ca.clone(),
                            ty_sym(identity::<List<u8>>(List::literal(b">"))),
                        ),
                    ),
                    append(
                        replicate(
                            match ((
                                ({
                                    let (m, n) = (b.clone(), x1ca.clone());
                                    if (m <= n) { BigInt::ZERO } else { m - n }
                                })
                                .clone(),
                                <BigInt as One>::one().clone(),
                            )) {
                                (m, n) => {
                                    if (m <= n) {
                                        BigInt::ZERO
                                    } else {
                                        m - n
                                    }
                                }
                            },
                            ty_sym(identity::<List<u8>>(List::literal(b">"))),
                        ),
                        ys.clone(),
                    ),
                ))
            } else {
                ty_take_angles(
                    {
                        let (m, n) = (x1ca + a, b);
                        if (m <= n) { BigInt::ZERO } else { m - n }
                    },
                    identity::<List<Lexeme>>(List::cons(y.clone(), x2ca.clone())),
                    ys.clone(),
                )
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn ty_open_angles(xa: List<Lexeme>) -> Option<(List<Lexeme>, List<Lexeme>)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => Option::<(List<Lexeme>, List<Lexeme>)>::None,
        Option::Some((Lexeme::Atom(LexKind::NameTok, _), _)) => {
            Option::<(List<Lexeme>, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
            Option::<(List<Lexeme>, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Atom(LexKind::PunctTok, x2a), ys)) => {
            if (crate::Bytes::text_equal(x2a.clone(), identity::<List<u8>>(List::literal(b"<")))) {
                ty_take_angles(
                    BigInt::ZERO,
                    identity::<List<Lexeme>>(List::nil()),
                    ys.clone(),
                )
            } else {
                if (crate::Bytes::text_equal(
                    x2a.clone(),
                    identity::<List<u8>>(List::literal(b"<<")),
                )) {
                    ty_take_angles(
                        <BigInt as One>::one(),
                        identity::<List<Lexeme>>(List::cons(
                            ty_sym(identity::<List<u8>>(List::literal(b"<"))),
                            identity::<List<Lexeme>>(List::nil()),
                        )),
                        ys.clone(),
                    )
                } else {
                    Option::<(List<Lexeme>, List<Lexeme>)>::None
                }
            }
        }
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
            Option::<(List<Lexeme>, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Group(_, _), _)) => Option::<(List<Lexeme>, List<Lexeme>)>::None,
        _ => panic!("non-exhaustive match"),
    }
}

pub fn ty_map_options<B, A>(x1ba: Rc<dyn Fn(A) -> Option<B>>, xaa: List<A>) -> Option<List<B>>
where
    A: Clone + 'static,
    B: Clone + 'static,
{
    match (crate::Bytes::uncons(xaa.clone())) {
        Option::<(A, List<A>)>::None => Option::Some(identity::<List<B>>(List::nil())),
        Option::Some((y, ys)) => match ((*x1ba)(y.clone())) {
            Option::<B>::None => Option::<List<B>>::None,
            Option::Some(ya) => crate::runtime::Option::map_option_borrowed(
                ({
                    let y_cap = ya.clone();
                    Rc::new(move |a: List<B>| -> List<B> {
                        identity::<List<B>>(List::cons(y_cap.clone(), a.clone()))
                    })
                }) as Rc<dyn Fn(List<B>) -> List<B>>,
                &ty_map_options(x1ba.clone(), ys.clone()),
            ),
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn ty_lifetime(x0: Lexeme) -> Option<List<u8>> {
    crate::parser::ty_lifetime_borrowed(&x0)
}

pub(crate) fn ty_lifetime_borrowed(x0: &Lexeme) -> Option<List<u8>> {
    match (x0) {
        Lexeme::Atom(k, s) => {
            if ((crate::parser::equal_lex_kind_borrowed(k, &LexKind::NameTok)
                || crate::parser::equal_lex_kind_borrowed(k, &LexKind::LiteralTok))
                && (!crate::Bytes::text_equal(tl((*s).clone()), identity::<List<u8>>(List::nil()))
                    && (hd((*s).clone()) == b'\''
                        && (!(last((*s).clone()) == b'\'')
                            && (decl_name(tl((*s).clone()))
                                || member(
                                    identity::<List<List<u8>>>(List::cons(
                                        identity::<List<u8>>(List::literal(b"static")),
                                        identity::<List<List<u8>>>(List::cons(
                                            identity::<List<u8>>(List::literal(b"_")),
                                            identity::<List<List<u8>>>(List::nil()),
                                        )),
                                    )),
                                    tl((*s).clone()),
                                ))))))
            {
                Option::Some((*s).clone())
            } else {
                Option::<List<u8>>::None
            }
        }
        Lexeme::Group(_, _) => Option::<List<u8>>::None,
    }
}

pub fn read_lifetime(tab: Symtab, t: Lexeme) -> Option<Lt> {
    match (crate::parser::ty_lifetime_borrowed(&t.clone())) {
        Option::<List<u8>>::None => Option::<Lt>::None,
        Option::Some(s) => {
            if (crate::Bytes::text_equal(
                tl(s.clone()),
                identity::<List<u8>>(List::literal(b"static")),
            )) {
                Option::Some(Lt::LtStatic)
            } else {
                if (crate::Bytes::text_equal(
                    tl(s.clone()),
                    identity::<List<u8>>(List::literal(b"_")),
                )) {
                    Option::Some(Lt::LtAnon)
                } else {
                    crate::runtime::Option::map_option_borrowed(
                        Rc::new(move |a: u64| -> Lt { Lt::LtNamed(a) }) as Rc<dyn Fn(u64) -> Lt>,
                        &symbol(tab.clone(), tl(s.clone())),
                    )
                }
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn ty_starts(x1ba: Lexeme, xaa: List<Lexeme>) -> bool {
    match (crate::Bytes::uncons(xaa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => false,
        Option::Some((y, _)) => crate::parser::ty_same_atom_borrowed(&x1ba.clone(), &y.clone()),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_type(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<(Ty, List<Lexeme>)> {
    if (fuel.clone() == BigInt::ZERO) {
        Option::<(Ty, List<Lexeme>)>::None
    } else {
        match (crate::Bytes::uncons(ts.clone())) {
            Option::<(Lexeme, List<Lexeme>)>::None => Option::<(Ty, List<Lexeme>)>::None,
            Option::Some((Lexeme::Atom(LexKind::NameTok, s), ys)) => {
                if (crate::Bytes::text_equal(s.clone(), identity::<List<u8>>(List::literal(b"_"))))
                {
                    Option::Some((Ty::TyInfer, ys.clone()))
                } else {
                    if (crate::Bytes::text_equal(
                        s.clone(),
                        identity::<List<u8>>(List::literal(b"dyn")),
                    )) {
                        match (crate::Bytes::uncons(ys.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                Option::<(Ty, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Atom(LexKind::NameTok, f), ysa)) => {
                                match (crate::Bytes::uncons(ysa.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        Option::<(Ty, List<Lexeme>)>::None
                                    }
                                    Option::Some((Lexeme::Atom(_, _), _)) => {
                                        Option::<(Ty, List<Lexeme>)>::None
                                    }
                                    Option::Some((Lexeme::Group(Delim::Round, p0), ysb)) => {
                                        let args = *p0;
                                        if (crate::Bytes::text_equal(
                                            f.clone(),
                                            identity::<List<u8>>(List::literal(b"Fn")),
                                        )) {
                                            bind(
                                                ty_map_options(
                                                    ({
                                                        let tab_cap = tab.clone();
                                                        let fuel_cap = fuel.clone();
                                                        Rc::new(
                                                            move |a: List<Lexeme>| -> Option<Ty> {
                                                                whole(
                                                                    ({
                                                                        let tab_capa =
                                                                            tab_cap.clone();
                                                                        let fuel_capa =
                                                                            fuel_cap.clone();
                                                                        Rc::new(move |aa: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                        read_type(match ((fuel_capa.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                          }, tab_capa.clone(), aa.clone())
                                      })
                                                                    })
                                                                        as Rc<
                                                                            dyn Fn(
                                                                                List<Lexeme>,
                                                                            )
                                                                                -> Option<(
                                                                                Ty,
                                                                                List<Lexeme>,
                                                                            )>,
                                                                        >,
                                                                    a.clone(),
                                                                )
                                                            },
                                                        )
                                                    })
                                                        as Rc<dyn Fn(List<Lexeme>) -> Option<Ty>>,
                                                    ty_csv(args.clone()),
                                                ),
                                                ({
                                                    let tab_cap = tab.clone();
                                                    let fuel_cap = fuel;
                                                    let ys_cap = ysb.clone();
                                                    Rc::new(move |params: List<Ty>| -> Option<(Ty, List<Lexeme>)> {
                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"->"))),
                                ys_cap.clone())) {
                              crate::runtime::Option::map_option_borrowed(({
                                    let params_cap = params.clone();
                                    Rc::new(move |a: (Ty, List<Lexeme>)| -> (Ty, List<Lexeme>) {
                                        {
                                          let (t, aa) = a.clone();
                                          (Ty::TyDynFn(Box::new(params_cap.clone()), Box::new(t.clone())),
                                            aa.clone())
                                        }
                                      })
                                  }) as Rc<dyn Fn((Ty, List<Lexeme>)) -> (Ty, List<Lexeme>)>,
                                &read_type(match ((fuel_cap.clone(), <BigInt as One>::one().clone())) {
                                    (m, n) => if (m <= n) {
                                      BigInt::ZERO
                                    } else {
                                      m - n
                                    }
                                  }, tab_cap.clone(), tl(ys_cap.clone())))
                            } else {
                              Option::Some((Ty::TyDynFn(Box::new(params.clone()), Box::new(Ty::TyUnit)),
                                  ys_cap.clone()))
                            }
                          })
                                                })
                                                    as Rc<
                                                        dyn Fn(
                                                            List<Ty>,
                                                        )
                                                            -> Option<(Ty, List<Lexeme>)>,
                                                    >,
                                            )
                                        } else {
                                            Option::<(Ty, List<Lexeme>)>::None
                                        }
                                    }
                                    Option::Some((Lexeme::Group(Delim::Square, _), _)) => {
                                        Option::<(Ty, List<Lexeme>)>::None
                                    }
                                    Option::Some((Lexeme::Group(Delim::Curly, _), _)) => {
                                        Option::<(Ty, List<Lexeme>)>::None
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
                                Option::<(Ty, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => {
                                Option::<(Ty, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                                Option::<(Ty, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Group(_, _), _)) => {
                                Option::<(Ty, List<Lexeme>)>::None
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    } else {
                        bind(
                            read_path(tab.clone(), ts.clone()),
                            ({
                                let fuel_cap = fuel;
                                let tab_cap = tab.clone();
                                Rc::new(move |a: (List<u64>, List<Lexeme>)| -> Option<(Ty,
                    List<Lexeme>)> {
                    {
                      let (p, r) = a.clone();
                      match (ty_open_angles(r.clone())) {
                        Option::<(List<Lexeme>, List<Lexeme>)>::None => Option::Some((path_type(tab_cap.clone(),
                              p.clone(), identity::<List<Ty>>(List::nil())), r.clone())),
                        Option::Some((asa, more)) => crate::runtime::Option::map_option_borrowed(({
                              let more_cap = more.clone();
                              let p_cap = p.clone();
                              let tab_capa = tab_cap.clone();
                              Rc::new(move |tsa: List<Ty>| -> (Ty, List<Lexeme>) {
                                  (path_type(tab_capa.clone(), p_cap.clone(), tsa.clone()),
                                    more_cap.clone())
                                })
                            }) as Rc<dyn Fn(List<Ty>) -> (Ty, List<Lexeme>)>, &ty_map_options(({
                                let tab_capa = tab_cap.clone();
                                let fuel_capa = fuel_cap.clone();
                                Rc::new(move |aa: List<Lexeme>| -> Option<Ty> {
                                    whole(({
                                          let tab_capb = tab_capa.clone();
                                          let fuel_capb = fuel_capa.clone();
                                          Rc::new(move |ab: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                            read_type(match ((fuel_capb.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capb.clone(), ab.clone())
                                            })
                                        }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>>,
                                      aa.clone())
                                  })
                              }) as Rc<dyn Fn(List<Lexeme>) -> Option<Ty>>, ty_csv(asa.clone()))),
                        _ => panic!("non-exhaustive match")
                      }
                    }
                  })
                            })
                                as Rc<
                                    dyn Fn((List<u64>, List<Lexeme>)) -> Option<(Ty, List<Lexeme>)>,
                                >,
                        )
                    }
                }
            }
            Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
                Option::<(Ty, List<Lexeme>)>::None
            }
            Option::Some((Lexeme::Atom(LexKind::PunctTok, s), ys)) => {
                if (crate::Bytes::text_equal(s.clone(), identity::<List<u8>>(List::literal(b"&"))))
                {
                    match (match (crate::Bytes::uncons(ys.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => {
                            (Option::<Lt>::None, identity::<List<Lexeme>>(List::nil()))
                        }
                        Option::Some((y, ysa)) => match (read_lifetime(tab.clone(), y.clone())) {
                            Option::<Lt>::None => (Option::<Lt>::None, ys.clone()),
                            Option::Some(lt) => (Option::Some(lt), ysa.clone()),
                            _ => panic!("non-exhaustive match"),
                        },
                        _ => panic!("non-exhaustive match"),
                    }) {
                        (l, tail) => {
                            let (m, taila) = take_mut(tail.clone());
                            crate::runtime::Option::map_option_borrowed(
                                ({
                                    let m_cap = m;
                                    let l_cap = l.clone();
                                    Rc::new(move |a: (Ty, List<Lexeme>)| -> (Ty, List<Lexeme>) {
                                        {
                                            let (t, aa) = a.clone();
                                            (
                                                Ty::TyRef(
                                                    l_cap.clone(),
                                                    m_cap.clone(),
                                                    Box::new(t.clone()),
                                                ),
                                                aa.clone(),
                                            )
                                        }
                                    })
                                })
                                    as Rc<dyn Fn((Ty, List<Lexeme>)) -> (Ty, List<Lexeme>)>,
                                &read_type(
                                    match ((fuel, <BigInt as One>::one().clone())) {
                                        (m, n) => {
                                            if (m <= n) {
                                                BigInt::ZERO
                                            } else {
                                                m - n
                                            }
                                        }
                                    },
                                    tab.clone(),
                                    taila.clone(),
                                ),
                            )
                        }
                        _ => panic!("non-exhaustive match"),
                    }
                } else {
                    if (crate::Bytes::text_equal(
                        s.clone(),
                        identity::<List<u8>>(List::literal(b"&&")),
                    )) {
                        crate::runtime::Option::map_option_borrowed(
                            Rc::new(move |a: (Ty, List<Lexeme>)| -> (Ty, List<Lexeme>) {
                                apfst(
                                    Rc::new(move |aa: Ty| -> Ty {
                                        Ty::TyRef(
                                            Option::<Lt>::None,
                                            Mut::Shared,
                                            Box::new(aa.clone()),
                                        )
                                    }) as Rc<dyn Fn(Ty) -> Ty>,
                                    a.clone(),
                                )
                            })
                                as Rc<dyn Fn((Ty, List<Lexeme>)) -> (Ty, List<Lexeme>)>,
                            &read_type(
                                match ((fuel, <BigInt as One>::one().clone())) {
                                    (m, n) => {
                                        if (m <= n) {
                                            BigInt::ZERO
                                        } else {
                                            m - n
                                        }
                                    }
                                },
                                tab.clone(),
                                identity::<List<Lexeme>>(List::cons(
                                    ty_sym(identity::<List<u8>>(List::literal(b"&"))),
                                    ys.clone(),
                                )),
                            ),
                        )
                    } else {
                        if (crate::Bytes::text_equal(
                            s.clone(),
                            identity::<List<u8>>(List::literal(b"!")),
                        )) {
                            Option::Some((Ty::TyNever, ys.clone()))
                        } else {
                            if (crate::Bytes::text_equal(
                                s.clone(),
                                identity::<List<u8>>(List::literal(b"::")),
                            )) {
                                bind(
                                    read_path(tab.clone(), ts.clone()),
                                    ({
                                        let fuel_cap = fuel;
                                        let tab_cap = tab.clone();
                                        Rc::new(move |a: (List<u64>, List<Lexeme>)| -> Option<(Ty,
                        List<Lexeme>)> {
                        {
                          let (p, r) = a.clone();
                          match (ty_open_angles(r.clone())) {
                            Option::<(List<Lexeme>, List<Lexeme>)>::None => Option::Some((path_type(tab_cap.clone(),
                                  p.clone(), identity::<List<Ty>>(List::nil())), r.clone())),
                            Option::Some((asa, more)) => crate::runtime::Option::map_option_borrowed(({
                                  let more_cap = more.clone();
                                  let p_cap = p.clone();
                                  let tab_capa = tab_cap.clone();
                                  Rc::new(move |tsa: List<Ty>| -> (Ty, List<Lexeme>) {
                                      (path_type(tab_capa.clone(), p_cap.clone(), tsa.clone()),
                                        more_cap.clone())
                                    })
                                }) as Rc<dyn Fn(List<Ty>) -> (Ty, List<Lexeme>)>, &ty_map_options(({
                                    let tab_capa = tab_cap.clone();
                                    let fuel_capa = fuel_cap.clone();
                                    Rc::new(move |aa: List<Lexeme>| -> Option<Ty> {
                                        whole(({
                                            let tab_capb = tab_capa.clone();
                                            let fuel_capb = fuel_capa.clone();
                                            Rc::new(move |ab: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                            read_type(match ((fuel_capb.clone(), <BigInt as One>::one().clone())) {
                                            (m, n) => if (m <= n) {
                                            BigInt::ZERO
                                            } else {
                                            m - n
                                            }
                                            }, tab_capb.clone(), ab.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>>,
                                          aa.clone())
                                      })
                                  }) as Rc<dyn Fn(List<Lexeme>) -> Option<Ty>>, ty_csv(asa.clone()))),
                            _ => panic!("non-exhaustive match")
                          }
                        }
                      })
                                    })
                                        as Rc<
                                            dyn Fn(
                                                (List<u64>, List<Lexeme>),
                                            )
                                                -> Option<(Ty, List<Lexeme>)>,
                                        >,
                                )
                            } else {
                                Option::<(Ty, List<Lexeme>)>::None
                            }
                        }
                    }
                }
            }
            Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                Option::<(Ty, List<Lexeme>)>::None
            }
            Option::Some((Lexeme::Group(Delim::Round, p0), ys)) => {
                let args = *p0;
                crate::runtime::Option::map_option_borrowed(
                    ({
                        let ys_cap = ys.clone();
                        let args_cap = args.clone();
                        Rc::new(move |tsa: List<Ty>| -> (Ty, List<Lexeme>) {
                            (
                                match (crate::Bytes::uncons(tsa.clone())) {
                                    Option::<(Ty, List<Ty>)>::None => Ty::TyUnit,
                                    Option::Some((y, ysa)) => {
                                        match (crate::Bytes::uncons(ysa.clone())) {
                                            Option::<(Ty, List<Ty>)>::None => {
                                                if (<List<List<Lexeme>> as Equal>::equal(
                                                    ty_parts(
                                                        ty_sym(identity::<List<u8>>(
                                                            List::literal(b","),
                                                        )),
                                                        args_cap.clone(),
                                                    ),
                                                    identity::<List<List<Lexeme>>>(List::cons(
                                                        args_cap.clone(),
                                                        identity::<List<List<Lexeme>>>(List::nil()),
                                                    )),
                                                )) {
                                                    y.clone()
                                                } else {
                                                    Ty::TyTuple(Box::new(identity::<List<Ty>>(
                                                        List::cons(
                                                            y.clone(),
                                                            identity::<List<Ty>>(List::nil()),
                                                        ),
                                                    )))
                                                }
                                            }
                                            Option::Some((_, _)) => {
                                                Ty::TyTuple(Box::new(tsa.clone()))
                                            }
                                            _ => panic!("non-exhaustive match"),
                                        }
                                    }
                                    _ => panic!("non-exhaustive match"),
                                },
                                ys_cap.clone(),
                            )
                        })
                    }) as Rc<dyn Fn(List<Ty>) -> (Ty, List<Lexeme>)>,
                    &ty_map_options(
                        ({
                            let tab_cap = tab.clone();
                            Rc::new(move |a: List<Lexeme>| -> Option<Ty> {
                                whole(
                                    ({
                                        let tab_capa = tab_cap.clone();
                                        let fuel_capa = fuel.clone();
                                        Rc::new(
                                            move |aa: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                                read_type(
                                                    match ((
                                                        fuel_capa.clone(),
                                                        <BigInt as One>::one().clone(),
                                                    )) {
                                                        (m, n) => {
                                                            if (m <= n) {
                                                                BigInt::ZERO
                                                            } else {
                                                                m - n
                                                            }
                                                        }
                                                    },
                                                    tab_capa.clone(),
                                                    aa.clone(),
                                                )
                                            },
                                        )
                                    })
                                        as Rc<dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>>,
                                    a.clone(),
                                )
                            })
                        }) as Rc<dyn Fn(List<Lexeme>) -> Option<Ty>>,
                        ty_csv(args.clone()),
                    ),
                )
            }
            Option::Some((Lexeme::Group(Delim::Square, p0), ys)) => {
                let args = *p0;
                match (crate::Bytes::uncons(ty_parts(
                    ty_sym(identity::<List<u8>>(List::literal(b";"))),
                    args.clone(),
                ))) {
                    Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => {
                        Option::<(Ty, List<Lexeme>)>::None
                    }
                    Option::Some((y, ysa)) => match (crate::Bytes::uncons(ysa.clone())) {
                        Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => {
                            crate::runtime::Option::map_option_borrowed(
                                ({
                                    let ys_cap = ys.clone();
                                    Rc::new(move |t: Ty| -> (Ty, List<Lexeme>) {
                                        (Ty::TySlice(Box::new(t.clone())), ys_cap.clone())
                                    })
                                })
                                    as Rc<dyn Fn(Ty) -> (Ty, List<Lexeme>)>,
                                &whole(
                                    ({
                                        let tab_cap = tab.clone();
                                        Rc::new(
                                            move |a: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                                read_type(
                                                    match ((
                                                        fuel.clone(),
                                                        <BigInt as One>::one().clone(),
                                                    )) {
                                                        (m, n) => {
                                                            if (m <= n) {
                                                                BigInt::ZERO
                                                            } else {
                                                                m - n
                                                            }
                                                        }
                                                    },
                                                    tab_cap.clone(),
                                                    a.clone(),
                                                )
                                            },
                                        )
                                    })
                                        as Rc<dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>>,
                                    y.clone(),
                                ),
                            )
                        }
                        Option::Some((ya, ysaa)) => match (crate::Bytes::uncons(ya.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                Option::<(Ty, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Atom(LexKind::NameTok, _), _)) => {
                                Option::<(Ty, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Atom(LexKind::LiteralTok, n), ysb)) => {
                                match (crate::Bytes::uncons(ysb.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        match (crate::Bytes::uncons(ysaa.clone())) {
                                            Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => {
                                                crate::runtime::Option::bind_borrowed(
                                                    &whole(
                                                        ({
                                                            let tab_cap = tab.clone();
                                                            Rc::new(move |a: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                              read_type(match ((fuel.clone(), <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, tab_cap.clone(), a.clone())
                            })
                                                        })
                                                            as Rc<
                                                                dyn Fn(
                                                                    List<Lexeme>,
                                                                )
                                                                    -> Option<(
                                                                    Ty,
                                                                    List<Lexeme>,
                                                                )>,
                                                            >,
                                                        y.clone(),
                                                    ),
                                                    ({
                                                        let ys_cap = ys.clone();
                                                        let n_cap = n.clone();
                                                        Rc::new(move |t: Ty| -> Option<(Ty, List<Lexeme>)> {
                            crate::runtime::Option::bind_borrowed(&decode_integer(n_cap.clone()),
                              ({
                                  let ys_capa = ys_cap.clone();
                                  let t_cap = t.clone();
                                  Rc::new(move |a: (BigInt, Option<IntTy>)| -> Option<(Ty,
                                      List<Lexeme>)> {
                                      {
                                        let (v, suffix) = a.clone();
                                        if (crate::runtime::Option::is_none_borrowed(&suffix)) {
                                          Option::Some((Ty::TyArray(Box::new(t_cap.clone()), nat(v.clone())),
                                            ys_capa.clone()))
                                        } else {
                                          Option::<(Ty, List<Lexeme>)>::None
                                        }
                                      }
                                    })
                                }) as Rc<dyn Fn((BigInt, Option<IntTy>)) -> Option<(Ty,
                                List<Lexeme>)>>)
                          })
                                                    })
                                                        as Rc<
                                                            dyn Fn(
                                                                Ty,
                                                            )
                                                                -> Option<(Ty, List<Lexeme>)>,
                                                        >,
                                                )
                                            }
                                            Option::Some((_, _)) => {
                                                Option::<(Ty, List<Lexeme>)>::None
                                            }
                                            _ => panic!("non-exhaustive match"),
                                        }
                                    }
                                    Option::Some((_, _)) => Option::<(Ty, List<Lexeme>)>::None,
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => {
                                Option::<(Ty, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                                Option::<(Ty, List<Lexeme>)>::None
                            }
                            Option::Some((Lexeme::Group(_, _), _)) => {
                                Option::<(Ty, List<Lexeme>)>::None
                            }
                            _ => panic!("non-exhaustive match"),
                        },
                        _ => panic!("non-exhaustive match"),
                    },
                    _ => panic!("non-exhaustive match"),
                }
            }
            Option::Some((Lexeme::Group(Delim::Curly, _), _)) => Option::<(Ty, List<Lexeme>)>::None,
            _ => panic!("non-exhaustive match"),
        }
    }
}

pub fn take_name(x1fa: Symtab, xa: List<Lexeme>) -> Option<(u64, List<Lexeme>)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => Option::<(u64, List<Lexeme>)>::None,
        Option::Some((Lexeme::Atom(LexKind::NameTok, x3a), ys)) => {
            if (decl_name(x3a.clone())) {
                crate::runtime::Option::map_option_borrowed(
                    ({
                        let ys_cap = ys.clone();
                        Rc::new(move |n: u64| -> (u64, List<Lexeme>) { (n, ys_cap.clone()) })
                    }) as Rc<dyn Fn(u64) -> (u64, List<Lexeme>)>,
                    &symbol(x1fa.clone(), x3a.clone()),
                )
            } else {
                Option::<(u64, List<Lexeme>)>::None
            }
        }
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
            Option::<(u64, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => {
            Option::<(u64, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
            Option::<(u64, List<Lexeme>)>::None
        }
        Option::Some((Lexeme::Group(_, _), _)) => Option::<(u64, List<Lexeme>)>::None,
        _ => panic!("non-exhaustive match"),
    }
}

pub fn header_end(x0: Lexeme) -> bool {
    crate::parser::header_end_borrowed(&x0)
}

pub(crate) fn header_end_borrowed(x0: &Lexeme) -> bool {
    match (x0) {
        Lexeme::Group(Delim::Curly, _) => true,
        Lexeme::Atom(LexKind::PunctTok, p) => {
            crate::Bytes::text_equal((*p).clone(), identity::<List<u8>>(List::literal(b";")))
                || crate::Bytes::text_equal((*p).clone(), identity::<List<u8>>(List::literal(b"=")))
        }
        Lexeme::Atom(LexKind::NameTok, _) => false,
        Lexeme::Atom(LexKind::LiteralTok, _) => false,
        Lexeme::Atom(LexKind::CommentTok, _) => false,
        Lexeme::Group(Delim::Round, _) => false,
        Lexeme::Group(Delim::Square, _) => false,
    }
}

pub fn read_bound(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<Bound> {
    match (crate::Bytes::uncons(ts.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => {
            bind(
                read_path(tab.clone(), ts.clone()),
                ({
                    let tab_cap = tab.clone();
                    Rc::new(move |a: (List<u64>, List<Lexeme>)| -> Option<Bound> {
                        {
                            let (p, r) = a.clone();
                            match (crate::Bytes::uncons(r.clone())) {
                                Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(
                                    Bound::BTrait(p.clone(), identity::<List<Ty>>(List::nil())),
                                ),
                                Option::Some((_, _)) => crate::runtime::Option::bind_borrowed(
                                    &ty_open_angles(r.clone()),
                                    ({
                                        let tab_capa = tab_cap.clone();
                                        let fuel_capa = fuel.clone();
                                        let p_cap = p.clone();
                                        Rc::new(move |aa: (List<Lexeme>, List<Lexeme>)| -> Option<Bound> {
                            {
                              let (args, tail) = aa.clone();
                              if (null(tail.clone())) {
                                crate::runtime::Option::map_option_borrowed(({
                                      let p_capa = p_cap.clone();
                                      Rc::new(move |ab: List<Ty>| -> Bound {
                                          Bound::BTrait(p_capa.clone(), ab.clone())
                                        })
                                    }) as Rc<dyn Fn(List<Ty>) -> Bound>, &ty_map_options(({
                                        let tab_capb = tab_capa.clone();
                                        let fuel_capb = fuel_capa.clone();
                                        Rc::new(move |ab: List<Lexeme>| -> Option<Ty> {
                                            whole(({
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            Rc::new(move |ac: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                            read_type(fuel_capc.clone(), tab_capc.clone(), ac.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>>,
                                            ab.clone())
                                          })
                                      }) as Rc<dyn Fn(List<Lexeme>) -> Option<Ty>>, ty_csv(args.clone())))
                              } else {
                                Option::<Bound>::None
                              }
                            }
                          })
                                    })
                                        as Rc<
                                            dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<Bound>,
                                        >,
                                ),
                                _ => panic!("non-exhaustive match"),
                            }
                        }
                    })
                }) as Rc<dyn Fn((List<u64>, List<Lexeme>)) -> Option<Bound>>,
            )
        }
        Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
            Option::<(Lexeme, List<Lexeme>)>::None => match (read_lifetime(tab.clone(), y.clone()))
            {
                Option::<Lt>::None => crate::runtime::Option::map_option_borrowed(
                    Rc::new(move |p: List<u64>| -> Bound {
                        Bound::BTrait(p.clone(), identity::<List<Ty>>(List::nil()))
                    }) as Rc<dyn Fn(List<u64>) -> Bound>,
                    &whole(
                        ({
                            let tab_cap = tab.clone();
                            Rc::new(
                                move |a: List<Lexeme>| -> Option<(List<u64>, List<Lexeme>)> {
                                    read_path(tab_cap.clone(), a.clone())
                                },
                            )
                        })
                            as Rc<dyn Fn(List<Lexeme>) -> Option<(List<u64>, List<Lexeme>)>>,
                        ts.clone(),
                    ),
                ),
                Option::Some(l) => Option::Some(Bound::BLifetime(l)),
                _ => panic!("non-exhaustive match"),
            },
            Option::Some((_, _)) => bind(
                read_path(tab.clone(), ts.clone()),
                ({
                    let tab_cap = tab.clone();
                    Rc::new(move |a: (List<u64>, List<Lexeme>)| -> Option<Bound> {
                        {
                            let (p, r) = a.clone();
                            match (crate::Bytes::uncons(r.clone())) {
                                Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(
                                    Bound::BTrait(p.clone(), identity::<List<Ty>>(List::nil())),
                                ),
                                Option::Some((_, _)) => crate::runtime::Option::bind_borrowed(
                                    &ty_open_angles(r.clone()),
                                    ({
                                        let tab_capa = tab_cap.clone();
                                        let fuel_capa = fuel.clone();
                                        let p_cap = p.clone();
                                        Rc::new(move |aa: (List<Lexeme>, List<Lexeme>)| -> Option<Bound> {
                              {
                                let (args, tail) = aa.clone();
                                if (null(tail.clone())) {
                                  crate::runtime::Option::map_option_borrowed(({
                                        let p_capa = p_cap.clone();
                                        Rc::new(move |ab: List<Ty>| -> Bound {
                                            Bound::BTrait(p_capa.clone(), ab.clone())
                                          })
                                      }) as Rc<dyn Fn(List<Ty>) -> Bound>, &ty_map_options(({
                                          let tab_capb = tab_capa.clone();
                                          let fuel_capb = fuel_capa.clone();
                                          Rc::new(move |ab: List<Lexeme>| -> Option<Ty> {
                                            whole(({
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            Rc::new(move |ac: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                            read_type(fuel_capc.clone(), tab_capc.clone(), ac.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>>,
                                            ab.clone())
                                            })
                                        }) as Rc<dyn Fn(List<Lexeme>) -> Option<Ty>>, ty_csv(args.clone())))
                                } else {
                                  Option::<Bound>::None
                                }
                              }
                            })
                                    })
                                        as Rc<
                                            dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<Bound>,
                                        >,
                                ),
                                _ => panic!("non-exhaustive match"),
                            }
                        }
                    })
                }) as Rc<dyn Fn((List<u64>, List<Lexeme>)) -> Option<Bound>>,
            ),
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_pattern_integer(xa: List<Lexeme>) -> Option<Lit> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => Option::<Lit>::None,
        Option::Some((Lexeme::Atom(LexKind::NameTok, _), _)) => Option::<Lit>::None,
        Option::Some((Lexeme::Atom(LexKind::LiteralTok, xda), ys)) => {
            match (crate::Bytes::uncons(ys.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => match (read_literal_text(xda.clone())) {
                    Option::<Lit>::None => Option::<Lit>::None,
                    Option::Some(Lit::LUnit) => Option::<Lit>::None,
                    Option::Some(Lit::LBool(_)) => Option::<Lit>::None,
                    Option::Some(Lit::LInt(v, t)) => Option::Some(Lit::LInt(v, t)),
                    Option::Some(Lit::LChar(_)) => Option::<Lit>::None,
                    Option::Some(Lit::LByte(b)) => Option::Some(Lit::LByte(b)),
                    Option::Some(Lit::LStr(_)) => Option::<Lit>::None,
                    Option::Some(Lit::LByteStr(_)) => Option::<Lit>::None,
                    _ => panic!("non-exhaustive match"),
                },
                Option::Some((_, _)) => Option::<Lit>::None,
                _ => panic!("non-exhaustive match"),
            }
        }
        Option::Some((Lexeme::Atom(LexKind::PunctTok, xda), ys)) => {
            match (crate::Bytes::uncons(ys.clone())) {
                Option::<(Lexeme, List<Lexeme>)>::None => Option::<Lit>::None,
                Option::Some((Lexeme::Atom(LexKind::NameTok, _), _)) => Option::<Lit>::None,
                Option::Some((Lexeme::Atom(LexKind::LiteralTok, x1a), ysa)) => {
                    match (crate::Bytes::uncons(ysa.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => {
                            if (crate::Bytes::text_equal(
                                xda.clone(),
                                identity::<List<u8>>(List::literal(b"-")),
                            )) {
                                crate::runtime::Option::map_option_borrowed(
                                    Rc::new(move |a: (BigInt, Option<IntTy>)| -> Lit {
                                        {
                                            let (v, aa) = a;
                                            Lit::LInt(uminus_int(v.clone()), aa.clone())
                                        }
                                    })
                                        as Rc<dyn Fn((BigInt, Option<IntTy>)) -> Lit>,
                                    &decode_integer(x1a.clone()),
                                )
                            } else {
                                Option::<Lit>::None
                            }
                        }
                        Option::Some((_, _)) => Option::<Lit>::None,
                        _ => panic!("non-exhaustive match"),
                    }
                }
                Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => Option::<Lit>::None,
                Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => Option::<Lit>::None,
                Option::Some((Lexeme::Group(_, _), _)) => Option::<Lit>::None,
                _ => panic!("non-exhaustive match"),
            }
        }
        Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => Option::<Lit>::None,
        Option::Some((Lexeme::Group(_, _), _)) => Option::<Lit>::None,
        _ => panic!("non-exhaustive match"),
    }
}

pub fn split_plain(x1ba: Lexeme, xa: List<Lexeme>) -> (List<Lexeme>, List<Lexeme>) {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => (
            identity::<List<Lexeme>>(List::nil()),
            identity::<List<Lexeme>>(List::nil()),
        ),
        Option::Some((y, ys)) => {
            if (crate::parser::ty_same_atom_borrowed(&x1ba.clone(), &y.clone())) {
                (
                    identity::<List<Lexeme>>(List::nil()),
                    identity::<List<Lexeme>>(List::cons(y.clone(), ys.clone())),
                )
            } else {
                apfst(
                    ({
                        let y_cap = y.clone();
                        Rc::new(move |a: List<Lexeme>| -> List<Lexeme> {
                            identity::<List<Lexeme>>(List::cons(y_cap.clone(), a.clone()))
                        })
                    }) as Rc<dyn Fn(List<Lexeme>) -> List<Lexeme>>,
                    split_plain(x1ba.clone(), ys.clone()),
                )
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_integer_range_pattern(ts: List<Lexeme>) -> Option<Pat> {
    {
        let endpoint = Rc::new(move |xs: List<Lexeme>| -> Option<Option<Lit>> {
            if (null(xs.clone())) {
                Option::Some(Option::<Lit>::None)
            } else {
                crate::runtime::Option::map_option_borrowed(
                    Rc::new(move |a: Lit| -> Option<Lit> { Option::Some(a.clone()) })
                        as Rc<dyn Fn(Lit) -> Option<Lit>>,
                    &read_pattern_integer(xs.clone()),
                )
            }
        }) as Rc<dyn Fn(List<Lexeme>) -> Option<Option<Lit>>>;
        {
            let rangea = ({
                Rc::new(
                    move |lo: List<Lexeme>, kind: RangeK, hi: List<Lexeme>| -> Option<Pat> {
                        bind(
                            (*endpoint)(lo.clone()),
                            ({
                                let kind_cap = kind;
                                let hi_cap = hi.clone();
                                let endpoint_capa = endpoint.clone();
                                Rc::new(move |lower: Option<Lit>| -> Option<Pat> {
                                    crate::runtime::Option::bind_borrowed(
                                        &(*endpoint_capa)(hi_cap.clone()),
                                        ({
                                            let kind_capa = kind_cap.clone();
                                            let lower_cap = lower.clone();
                                            Rc::new(move |upper: Option<Lit>| -> Option<Pat> {
                                                Option::Some(Pat::PRange(
                                                    lower_cap.clone(),
                                                    kind_capa.clone(),
                                                    upper.clone(),
                                                ))
                                            })
                                        })
                                            as Rc<dyn Fn(Option<Lit>) -> Option<Pat>>,
                                    )
                                })
                            })
                                as Rc<dyn Fn(Option<Lit>) -> Option<Pat>>,
                        )
                    },
                )
            })
                as Rc<dyn Fn(List<Lexeme>, RangeK, List<Lexeme>) -> Option<Pat>>;
            {
                let (lo, xs) = split_plain(
                    ty_sym(identity::<List<u8>>(List::literal(b"..="))),
                    ts.clone(),
                );
                match (crate::Bytes::uncons(xs.clone())) {
                    Option::<(Lexeme, List<Lexeme>)>::None => {
                        let (loa, xsa) = split_plain(
                            ty_sym(identity::<List<u8>>(List::literal(b".."))),
                            ts.clone(),
                        );
                        match (crate::Bytes::uncons(xsa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => Option::<Pat>::None,
                            Option::Some((_, ys)) => {
                                if (null(loa.clone()) && null(ys.clone())) {
                                    Option::<Pat>::None
                                } else {
                                    (*rangea)(loa.clone(), RangeK::HalfOpen, ys.clone())
                                }
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                    Option::Some((_, ys)) => {
                        if (null(ys.clone())) {
                            Option::<Pat>::None
                        } else {
                            (*rangea)(lo.clone(), RangeK::Closed, ys.clone())
                        }
                    }
                    _ => panic!("non-exhaustive match"),
                }
            }
        }
    }
}

pub fn split_delimited(x1ba: Lexeme, xa: List<Lexeme>) -> List<List<Lexeme>> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => identity::<List<List<Lexeme>>>(List::nil()),
        Option::Some((y, ys)) => {
            let parts = split_delimited(x1ba.clone(), ys.clone());
            if (crate::parser::ty_same_atom_borrowed(&x1ba.clone(), &y.clone())) {
                identity::<List<List<Lexeme>>>(List::cons(
                    identity::<List<Lexeme>>(List::nil()),
                    parts.clone(),
                ))
            } else {
                match (crate::Bytes::uncons(parts.clone())) {
                    Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => {
                        identity::<List<List<Lexeme>>>(List::cons(
                            identity::<List<Lexeme>>(List::cons(
                                y.clone(),
                                identity::<List<Lexeme>>(List::nil()),
                            )),
                            identity::<List<List<Lexeme>>>(List::nil()),
                        ))
                    }
                    Option::Some((ya, a)) => identity::<List<List<Lexeme>>>(List::cons(
                        identity::<List<Lexeme>>(List::cons(y.clone(), ya.clone())),
                        a.clone(),
                    )),
                    _ => panic!("non-exhaustive match"),
                }
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn generic_args(
    fuel: BigInt,
    tab: Symtab,
    ts: List<Lexeme>,
) -> Option<(List<Ty>, List<Lexeme>)> {
    if (ty_starts(
        ty_sym(identity::<List<u8>>(List::literal(b"::"))),
        ts.clone(),
    )) {
        crate::runtime::Option::bind_borrowed(
            &ty_open_angles(tl(ts.clone())),
            ({
                let tab_cap = tab.clone();
                Rc::new(
                    move |a: (List<Lexeme>, List<Lexeme>)| -> Option<(List<Ty>, List<Lexeme>)> {
                        {
                            let (args, rest) = a.clone();
                            crate::runtime::Option::bind_borrowed(
                                &ty_map_options(
                                    ({
                                        let tab_capa = tab_cap.clone();
                                        let fuel_capa = fuel.clone();
                                        Rc::new(move |aa: List<Lexeme>| -> Option<Ty> {
                                            whole(
                                                ({
                                                    let tab_capb = tab_capa.clone();
                                                    let fuel_capb = fuel_capa.clone();
                                                    Rc::new(move |ab: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                      read_type(fuel_capb.clone(), tab_capb.clone(), ab.clone())
                                    })
                                                })
                                                    as Rc<
                                                        dyn Fn(
                                                            List<Lexeme>,
                                                        )
                                                            -> Option<(Ty, List<Lexeme>)>,
                                                    >,
                                                aa.clone(),
                                            )
                                        })
                                    })
                                        as Rc<dyn Fn(List<Lexeme>) -> Option<Ty>>,
                                    ty_csv(args.clone()),
                                ),
                                ({
                                    let rest_cap = rest.clone();
                                    Rc::new(
                                        move |tys: List<Ty>| -> Option<(List<Ty>, List<Lexeme>)> {
                                            Option::Some((tys.clone(), rest_cap.clone()))
                                        },
                                    )
                                })
                                    as Rc<dyn Fn(List<Ty>) -> Option<(List<Ty>, List<Lexeme>)>>,
                            )
                        }
                    },
                )
            })
                as Rc<dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<(List<Ty>, List<Lexeme>)>>,
        )
    } else {
        Option::Some((identity::<List<Ty>>(List::nil()), ts.clone()))
    }
}

pub fn read_pattern(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<Pat> {
    if (fuel.clone() == BigInt::ZERO) {
        Option::<Pat>::None
    } else {
        {
            let parse = ({
                let tab_cap = tab.clone();
                let fuel_cap = fuel.clone();
                Rc::new(move |a: List<Lexeme>| -> Option<Pat> {
                    read_pattern(
                        match ((fuel_cap.clone(), <BigInt as One>::one().clone())) {
                            (m, n) => {
                                if (m <= n) {
                                    BigInt::ZERO
                                } else {
                                    m - n
                                }
                            }
                        },
                        tab_cap.clone(),
                        a.clone(),
                    )
                })
            }) as Rc<dyn Fn(List<Lexeme>) -> Option<Pat>>;
            let alts = split_delimited(
                ty_sym(identity::<List<u8>>(List::literal(b"|"))),
                ts.clone(),
            );
            if (<BigInt as One>::one() < size_list(alts.clone())) {
                crate::runtime::Option::map_option_borrowed(
                    Rc::new(move |a: List<Pat>| -> Pat { Pat::POr(Box::new(a.clone())) })
                        as Rc<dyn Fn(List<Pat>) -> Pat>,
                    &ty_map_options(parse.clone(), alts.clone()),
                )
            } else {
                match (read_integer_range_pattern(ts.clone())) {
                    Option::<Pat>::None => {
                        match (crate::Bytes::uncons(ts.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                let (lhs, xs) = split_plain(
                                    ty_sym(identity::<List<u8>>(List::literal(b"@"))),
                                    ts.clone(),
                                );
                                match (crate::Bytes::uncons(xs.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        match (read_path(tab.clone(), ts.clone())) {
                                            Option::<(List<u64>, List<Lexeme>)>::None => {
                                                Option::<Pat>::None
                                            }
                                            Option::Some((p, xsa)) => {
                                                match (crate::Bytes::uncons(xsa.clone())) {
                                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                                        Option::Some(Pat::PCtor(
                                                            PathRef::PathRef(
                                                                p.clone(),
                                                                Option::<List<u64>>::None,
                                                            ),
                                                            Box::new(Option::<List<Pat>>::None),
                                                        ))
                                                    }
                                                    Option::Some((
                                                        Lexeme::Atom(lex_kind, listb),
                                                        ys,
                                                    )) => bind(
                                                        generic_args(
                                                            match ((
                                                                fuel,
                                                                <BigInt as One>::one().clone(),
                                                            )) {
                                                                (m, n) => {
                                                                    if (m <= n) {
                                                                        BigInt::ZERO
                                                                    } else {
                                                                        m - n
                                                                    }
                                                                }
                                                            },
                                                            tab.clone(),
                                                            identity::<List<Lexeme>>(List::cons(
                                                                Lexeme::Atom(
                                                                    lex_kind,
                                                                    listb.clone(),
                                                                ),
                                                                ys.clone(),
                                                            )),
                                                        ),
                                                        ({
                                                            let tab_cap = tab.clone();
                                                            let p_cap = p.clone();
                                                            Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                              {
                                let (tsa, tail) = a.clone();
                                if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                    tail.clone())) {
                                  Option::<Pat>::None
                                } else {
                                  crate::runtime::Option::map_option_borrowed(({
                                        let ts_cap = tsa.clone();
                                        let p_capa = p_cap.clone();
                                        Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                          })
                                      }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                          let tab_capa = tab_cap.clone();
                                          Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                        }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                      tl(tail.clone())))
                                }
                              }
                            })
                                                        })
                                                            as Rc<
                                                                dyn Fn(
                                                                    (List<Ty>, List<Lexeme>),
                                                                )
                                                                    -> Option<Pat>,
                                                            >,
                                                    ),
                                                    Option::Some((
                                                        Lexeme::Group(Delim::Round, p0),
                                                        ys,
                                                    )) => {
                                                        let args = *p0;
                                                        match (crate::Bytes::uncons(ys.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                              let p_cap = p.clone();
                              Rc::new(move |a: List<Pat>| -> Pat {
                                  (*comp(({
                                          let p_capa = p_cap.clone();
                                          Rc::new(move |aa: Option<List<Pat>>| -> Pat {
                                            Pat::PCtor(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            Box::new(aa.clone()))
                                            })
                                        }) as Rc<dyn Fn(Option<List<Pat>>) -> Pat>, Rc::new(move |aa: List<Pat>| -> Option<List<Pat>> {
                                          Option::Some(aa.clone())
                                        }) as Rc<dyn Fn(List<Pat>) -> Option<List<Pat>>>))(a.clone())
                                })
                            }) as Rc<dyn Fn(List<Pat>) -> Pat>, &ty_map_options(parse.clone(),
                            ty_csv(args.clone()))), Option::Some((y, ysa)) => bind(generic_args(match ((fuel,
                                <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                  Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                    ysa.clone()))))), ({
                              let tab_cap = tab.clone();
                              let p_cap = p.clone();
                              Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                  {
                                    let (tsa, tail) = a.clone();
                                    if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        tail.clone())) {
                                      Option::<Pat>::None
                                    } else {
                                      crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                          }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                          tl(tail.clone())))
                                    }
                                  }
                                })
                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                        _ => panic!("non-exhaustive match")
                      }
                                                    }
                                                    Option::Some((
                                                        Lexeme::Group(Delim::Square, p0),
                                                        ys,
                                                    )) => {
                                                        let args = *p0;
                                                        bind(
                                                            generic_args(
                                                                match ((
                                                                    fuel,
                                                                    <BigInt as One>::one().clone(),
                                                                )) {
                                                                    (m, n) => {
                                                                        if (m <= n) {
                                                                            BigInt::ZERO
                                                                        } else {
                                                                            m - n
                                                                        }
                                                                    }
                                                                },
                                                                tab.clone(),
                                                                identity::<List<Lexeme>>(
                                                                    List::cons(
                                                                        Lexeme::Group(
                                                                            Delim::Square,
                                                                            Box::new(args.clone()),
                                                                        ),
                                                                        ys.clone(),
                                                                    ),
                                                                ),
                                                            ),
                                                            ({
                                                                let tab_cap = tab.clone();
                                                                let p_cap = p.clone();
                                                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                {
                                  let (tsa, tail) = a.clone();
                                  if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                      tail.clone())) {
                                    Option::<Pat>::None
                                  } else {
                                    crate::runtime::Option::map_option_borrowed(({
                                          let ts_cap = tsa.clone();
                                          let p_capa = p_cap.clone();
                                          Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                        }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                          }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                        tl(tail.clone())))
                                  }
                                }
                              })
                                                            })
                                                                as Rc<
                                                                    dyn Fn(
                                                                        (List<Ty>, List<Lexeme>),
                                                                    )
                                                                        -> Option<Pat>,
                                                                >,
                                                        )
                                                    }
                                                    Option::Some((
                                                        Lexeme::Group(Delim::Curly, p0),
                                                        ys,
                                                    )) => {
                                                        let args = *p0;
                                                        match (crate::Bytes::uncons(ys.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => {
                          let fields = ty_csv(args.clone());
                          let rest = !null(fields.clone()) && <List<Lexeme> as Equal>::equal(last(fields.clone()),
                            identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b".."))),
                                identity::<List<Lexeme>>(List::nil()))));
                          let field = ({
                              let parse_cap = parse.clone();
                              let tab_cap = tab.clone();
                              Rc::new(move |tokens: List<Lexeme>| -> Option<(u64, Pat)> {
                                  crate::runtime::Option::bind_borrowed(&take_name(tab_cap.clone(),
                                      tokens.clone()), ({
                                        let parse_capa = parse_cap.clone();
                                        Rc::new(move |a: (u64, List<Lexeme>)| -> Option<(u64,
                                            Pat)> {
                                            {
                                            let (n, more) = a.clone();
                                            if (null(more.clone())) {
                                            Option::Some((n, Pat::PRawIdent(n)))
                                            } else {
                                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            more.clone())) {
                                            crate::runtime::Option::map_option_borrowed(({
                                            Rc::new(move |aa: Pat| -> (u64, Pat) {
                                            (n, aa.clone())
                                            })
                                            }) as Rc<dyn Fn(Pat) -> (u64, Pat)>, &(*parse_capa)(tl(more.clone())))
                                            } else {
                                            Option::<(u64, Pat)>::None
                                            }
                                            }
                                            }
                                          })
                                      }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(u64,
                                      Pat)>>)
                                })
                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, Pat)>>;
                          crate::runtime::Option::map_option_borrowed(({
                                let rest_cap = rest;
                                let p_cap = p.clone();
                                Rc::new(move |fs: List<(u64, Pat)>| -> Pat {
                                    Pat::PStruct(PathRef::PathRef(p_cap.clone(), Option::<List<u64>>::None),
                                      Box::new(fs.clone()), rest_cap)
                                  })
                              }) as Rc<dyn Fn(List<(u64, Pat)>) -> Pat>, &ty_map_options(field,
                              if (rest) {
                                butlast(fields.clone())
                              } else {
                                fields.clone()
                              }))
                        }, Option::Some((y, ysa)) => bind(generic_args(match ((fuel,
                                <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                  Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                    ysa.clone()))))), ({
                              let tab_cap = tab.clone();
                              let p_cap = p.clone();
                              Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                  {
                                    let (tsa, tail) = a.clone();
                                    if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        tail.clone())) {
                                      Option::<Pat>::None
                                    } else {
                                      crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                          }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                          tl(tail.clone())))
                                    }
                                  }
                                })
                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                        _ => panic!("non-exhaustive match")
                      }
                                                    }
                                                    _ => panic!("non-exhaustive match"),
                                                }
                                            }
                                            _ => panic!("non-exhaustive match"),
                                        }
                                    }
                                    Option::Some((_, ys)) => bind(
                                        (*parse)(lhs.clone()),
                                        ({
                                            let ys_cap = ys.clone();
                                            let parse_cap = parse.clone();
                                            Rc::new(move |p: Pat| -> Option<Pat> {
                                                crate::runtime::Option::bind_borrowed(
                                                    &(*parse_cap)(ys_cap.clone()),
                                                    ({
                                                        let p_cap = p.clone();
                                                        Rc::new(move |q: Pat| -> Option<Pat> {
                                                            match (p_cap.clone()) {
                                                                Pat::PWild => Option::<Pat>::None,
                                                                Pat::PRawIdent(n) => {
                                                                    Option::Some(Pat::PAt(
                                                                        Mut::Shared,
                                                                        Ident::Raw(n),
                                                                        Box::new(q.clone()),
                                                                    ))
                                                                }
                                                                Pat::PVar(m, n) => {
                                                                    Option::Some(Pat::PAt(
                                                                        m.clone(),
                                                                        n.clone(),
                                                                        Box::new(q.clone()),
                                                                    ))
                                                                }
                                                                Pat::PAt(_, _, _) => {
                                                                    Option::<Pat>::None
                                                                }
                                                                Pat::PLit(_) => Option::<Pat>::None,
                                                                Pat::PRef(_, _) => {
                                                                    Option::<Pat>::None
                                                                }
                                                                Pat::PTuple(_) => {
                                                                    Option::<Pat>::None
                                                                }
                                                                Pat::PCtor(_, _) => {
                                                                    Option::<Pat>::None
                                                                }
                                                                Pat::PAssocUnit(_, _, _) => {
                                                                    Option::<Pat>::None
                                                                }
                                                                Pat::PStruct(_, _, _) => {
                                                                    Option::<Pat>::None
                                                                }
                                                                Pat::POr(_) => Option::<Pat>::None,
                                                                Pat::PRange(_, _, _) => {
                                                                    Option::<Pat>::None
                                                                }
                                                            }
                                                        })
                                                    })
                                                        as Rc<dyn Fn(Pat) -> Option<Pat>>,
                                                )
                                            })
                                        })
                                            as Rc<dyn Fn(Pat) -> Option<Pat>>,
                                    ),
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((Lexeme::Atom(LexKind::NameTok, s), ys)) => {
                                match (crate::Bytes::uncons(ys.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        if (crate::Bytes::text_equal(
                                            s.clone(),
                                            identity::<List<u8>>(List::literal(b"_")),
                                        )) {
                                            Option::Some(Pat::PWild)
                                        } else {
                                            match (read_lit(Lexeme::Atom(
                                                LexKind::NameTok,
                                                s.clone(),
                                            ))) {
                                                Option::<Lit>::None => {
                                                    crate::runtime::Option::map_option_borrowed(
                                                        Rc::new(move |a: u64| -> Pat {
                                                            Pat::PRawIdent(a)
                                                        })
                                                            as Rc<dyn Fn(u64) -> Pat>,
                                                        &(if (decl_name(s.clone())) {
                                                            symbol(tab.clone(), s.clone())
                                                        } else {
                                                            Option::<u64>::None
                                                        }),
                                                    )
                                                }
                                                Option::Some(l) => {
                                                    Option::Some(Pat::PLit(l.clone()))
                                                }
                                                _ => panic!("non-exhaustive match"),
                                            }
                                        }
                                    }
                                    Option::Some((Lexeme::Atom(LexKind::NameTok, sa), ysa)) => {
                                        match (crate::Bytes::uncons(ysa.clone())) {
                                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                                if (crate::Bytes::text_equal(
                                                    s.clone(),
                                                    identity::<List<u8>>(List::literal(b"mut")),
                                                ) && decl_name(sa.clone()))
                                                {
                                                    crate::runtime::Option::map_option_borrowed(
                                                        Rc::new(move |a: u64| -> Pat {
                                                            (*comp(
                                                                Rc::new(move |aa: Ident| -> Pat {
                                                                    Pat::PVar(Mut::Mut, aa.clone())
                                                                })
                                                                    as Rc<dyn Fn(Ident) -> Pat>,
                                                                Rc::new(move |aa: u64| -> Ident {
                                                                    Ident::Raw(aa)
                                                                })
                                                                    as Rc<dyn Fn(u64) -> Ident>,
                                                            ))(
                                                                a
                                                            )
                                                        })
                                                            as Rc<dyn Fn(u64) -> Pat>,
                                                        &symbol(tab.clone(), sa.clone()),
                                                    )
                                                } else {
                                                    Option::<Pat>::None
                                                }
                                            }
                                            Option::Some((_, _)) => {
                                                let (lhs, xs) = split_plain(
                                                    ty_sym(identity::<List<u8>>(List::literal(
                                                        b"@",
                                                    ))),
                                                    ts.clone(),
                                                );
                                                match (crate::Bytes::uncons(xs.clone())) {
                    Option::<(Lexeme, List<Lexeme>)>::None => match (read_path(tab.clone(),
                        ts.clone())) {
                      Option::<(List<u64>, List<Lexeme>)>::None => Option::<Pat>::None,
                      Option::Some((p, xsa)) => match (crate::Bytes::uncons(xsa.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(Pat::PCtor(PathRef::PathRef(p.clone(),
                              Option::<List<u64>>::None), Box::new(Option::<List<Pat>>::None))),
                        Option::Some((Lexeme::Atom(lex_kind, listb), ysb)) => bind(generic_args(match ((fuel,
                                <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Atom(lex_kind,
                                  listb.clone()), ysb.clone()))), ({
                              let tab_cap = tab.clone();
                              let p_cap = p.clone();
                              Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                  {
                                    let (tsa, tail) = a.clone();
                                    if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        tail.clone())) {
                                      Option::<Pat>::None
                                    } else {
                                      crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                          }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                          tl(tail.clone())))
                                    }
                                  }
                                })
                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                        Option::Some((Lexeme::Group(Delim::Round, p0), ysb)) => {
                          let args = *p0;
                          match (crate::Bytes::uncons(ysb.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                                  let p_cap = p.clone();
                                  Rc::new(move |a: List<Pat>| -> Pat {
                                      (*comp(({
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: Option<List<Pat>>| -> Pat {
                                            Pat::PCtor(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            Box::new(aa.clone()))
                                            })
                                            }) as Rc<dyn Fn(Option<List<Pat>>) -> Pat>, Rc::new(move |aa: List<Pat>| -> Option<List<Pat>> {
                                            Option::Some(aa.clone())
                                            }) as Rc<dyn Fn(List<Pat>) -> Option<List<Pat>>>))(a.clone())
                                    })
                                }) as Rc<dyn Fn(List<Pat>) -> Pat>, &ty_map_options(parse.clone(),
                                ty_csv(args.clone()))), Option::Some((y, ysc)) => bind(generic_args(match ((fuel,
                                    <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                      Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                        ysc.clone()))))), ({
                                  let tab_cap = tab.clone();
                                  let p_cap = p.clone();
                                  Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                      {
                                        let (tsa, tail) = a.clone();
                                        if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            tail.clone())) {
                                          Option::<Pat>::None
                                        } else {
                                          crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                        }
                                      }
                                    })
                                }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                            _ => panic!("non-exhaustive match")
                          }
                        }, Option::Some((Lexeme::Group(Delim::Square, p0), ysb)) => {
                          let args = *p0;
                          bind(generic_args(match ((fuel, <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Square,
                                    Box::new(args.clone())), ysb.clone()))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>)
                        }, Option::Some((Lexeme::Group(Delim::Curly, p0), ysb)) => {
                          let args = *p0;
                          match (crate::Bytes::uncons(ysb.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                              let fields = ty_csv(args.clone());
                              let rest = !null(fields.clone()) && <List<Lexeme> as Equal>::equal(last(fields.clone()),
                                identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b".."))),
                                    identity::<List<Lexeme>>(List::nil()))));
                              let field = ({
                                  let parse_cap = parse.clone();
                                  let tab_cap = tab.clone();
                                  Rc::new(move |tokens: List<Lexeme>| -> Option<(u64, Pat)> {
                                      crate::runtime::Option::bind_borrowed(&take_name(tab_cap.clone(),
                                          tokens.clone()), ({
                                            let parse_capa = parse_cap.clone();
                                            Rc::new(move |a: (u64, List<Lexeme>)| -> Option<(u64,
                                            Pat)> {
                                            {
                                            let (n, more) = a.clone();
                                            if (null(more.clone())) {
                                            Option::Some((n, Pat::PRawIdent(n)))
                                            } else {
                                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            more.clone())) {
                                            crate::runtime::Option::map_option_borrowed(({
                                            Rc::new(move |aa: Pat| -> (u64, Pat) {
                                            (n, aa.clone())
                                            })
                                            }) as Rc<dyn Fn(Pat) -> (u64, Pat)>, &(*parse_capa)(tl(more.clone())))
                                            } else {
                                            Option::<(u64, Pat)>::None
                                            }
                                            }
                                            }
                                            })
                                          }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(u64,
                                          Pat)>>)
                                    })
                                }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, Pat)>>;
                              crate::runtime::Option::map_option_borrowed(({
                                    let rest_cap = rest;
                                    let p_cap = p.clone();
                                    Rc::new(move |fs: List<(u64, Pat)>| -> Pat {
                                        Pat::PStruct(PathRef::PathRef(p_cap.clone(), Option::<List<u64>>::None),
                                          Box::new(fs.clone()), rest_cap)
                                      })
                                  }) as Rc<dyn Fn(List<(u64, Pat)>) -> Pat>, &ty_map_options(field,
                                  if (rest) {
                                    butlast(fields.clone())
                                  } else {
                                    fields.clone()
                                  }))
                            }, Option::Some((y, ysc)) => bind(generic_args(match ((fuel,
                                    <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                      Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                        ysc.clone()))))), ({
                                  let tab_cap = tab.clone();
                                  let p_cap = p.clone();
                                  Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                      {
                                        let (tsa, tail) = a.clone();
                                        if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            tail.clone())) {
                                          Option::<Pat>::None
                                        } else {
                                          crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                        }
                                      }
                                    })
                                }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                            _ => panic!("non-exhaustive match")
                          }
                        }, _ => panic!("non-exhaustive match")
                      }, _ => panic!("non-exhaustive match")
                    }, Option::Some((_, ysb)) => bind((*parse)(lhs.clone()),
                      ({
                          let ys_cap = ysb.clone();
                          let parse_cap = parse.clone();
                          Rc::new(move |p: Pat| -> Option<Pat> {
                              crate::runtime::Option::bind_borrowed(&(*parse_cap)(ys_cap.clone()),
                                ({
                                    let p_cap = p.clone();
                                    Rc::new(move |q: Pat| -> Option<Pat> {
                                        match (p_cap.clone()) {
                                          Pat::PWild => Option::<Pat>::None, Pat::PRawIdent(n) => Option::Some(Pat::PAt(Mut::Shared,
                                            Ident::Raw(n), Box::new(q.clone()))), Pat::PVar(m, n) => Option::Some(Pat::PAt(m.clone(),
                                            n.clone(), Box::new(q.clone()))), Pat::PAt(_, _, _) => Option::<Pat>::None,
                                          Pat::PLit(_) => Option::<Pat>::None, Pat::PRef(_, _) => Option::<Pat>::None,
                                          Pat::PTuple(_) => Option::<Pat>::None, Pat::PCtor(_,
                                            _) => Option::<Pat>::None, Pat::PAssocUnit(_, _, _) => Option::<Pat>::None,
                                          Pat::PStruct(_, _, _) => Option::<Pat>::None, Pat::POr(_) => Option::<Pat>::None,
                                          Pat::PRange(_, _, _) => Option::<Pat>::None
                                        }
                                      })
                                  }) as Rc<dyn Fn(Pat) -> Option<Pat>>)
                            })
                        }) as Rc<dyn Fn(Pat) -> Option<Pat>>), _ => panic!("non-exhaustive match")
                  }
                                            }
                                            _ => panic!("non-exhaustive match"),
                                        }
                                    }
                                    Option::Some((Lexeme::Atom(LexKind::LiteralTok, _), _)) => {
                                        let (lhs, xs) = split_plain(
                                            ty_sym(identity::<List<u8>>(List::literal(b"@"))),
                                            ts.clone(),
                                        );
                                        match (crate::Bytes::uncons(xs.clone())) {
                  Option::<(Lexeme, List<Lexeme>)>::None => match (read_path(tab.clone(),
                      ts.clone())) {
                    Option::<(List<u64>, List<Lexeme>)>::None => Option::<Pat>::None,
                    Option::Some((p, xsa)) => match (crate::Bytes::uncons(xsa.clone())) {
                      Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(Pat::PCtor(PathRef::PathRef(p.clone(),
                            Option::<List<u64>>::None), Box::new(Option::<List<Pat>>::None))),
                      Option::Some((Lexeme::Atom(lex_kind, listb), ysa)) => bind(generic_args(match ((fuel,
                              <BigInt as One>::one().clone())) {
                            (m, n) => if (m <= n) {
                              BigInt::ZERO
                            } else {
                              m - n
                            }
                          }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Atom(lex_kind,
                                listb.clone()), ysa.clone()))), ({
                            let tab_cap = tab.clone();
                            let p_cap = p.clone();
                            Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                {
                                  let (tsa, tail) = a.clone();
                                  if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                      tail.clone())) {
                                    Option::<Pat>::None
                                  } else {
                                    crate::runtime::Option::map_option_borrowed(({
                                          let ts_cap = tsa.clone();
                                          let p_capa = p_cap.clone();
                                          Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                        }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                          }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                        tl(tail.clone())))
                                  }
                                }
                              })
                          }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                      Option::Some((Lexeme::Group(Delim::Round, p0), ysa)) => {
                        let args = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                          Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                                let p_cap = p.clone();
                                Rc::new(move |a: List<Pat>| -> Pat {
                                    (*comp(({
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: Option<List<Pat>>| -> Pat {
                                            Pat::PCtor(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            Box::new(aa.clone()))
                                            })
                                          }) as Rc<dyn Fn(Option<List<Pat>>) -> Pat>, Rc::new(move |aa: List<Pat>| -> Option<List<Pat>> {
                                            Option::Some(aa.clone())
                                          }) as Rc<dyn Fn(List<Pat>) -> Option<List<Pat>>>))(a.clone())
                                  })
                              }) as Rc<dyn Fn(List<Pat>) -> Pat>, &ty_map_options(parse.clone(),
                              ty_csv(args.clone()))), Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                  <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                    Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                      ysb.clone()))))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                          _ => panic!("non-exhaustive match")
                        }
                      }, Option::Some((Lexeme::Group(Delim::Square, p0), ysa)) => {
                        let args = *p0;
                        bind(generic_args(match ((fuel, <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Square,
                                  Box::new(args.clone())), ysa.clone()))), ({
                              let tab_cap = tab.clone();
                              let p_cap = p.clone();
                              Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                  {
                                    let (tsa, tail) = a.clone();
                                    if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        tail.clone())) {
                                      Option::<Pat>::None
                                    } else {
                                      crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                          }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                          tl(tail.clone())))
                                    }
                                  }
                                })
                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>)
                      }, Option::Some((Lexeme::Group(Delim::Curly, p0), ysa)) => {
                        let args = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                          Option::<(Lexeme, List<Lexeme>)>::None => {
                            let fields = ty_csv(args.clone());
                            let rest = !null(fields.clone()) && <List<Lexeme> as Equal>::equal(last(fields.clone()),
                              identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b".."))),
                                  identity::<List<Lexeme>>(List::nil()))));
                            let field = ({
                                let parse_cap = parse.clone();
                                let tab_cap = tab.clone();
                                Rc::new(move |tokens: List<Lexeme>| -> Option<(u64, Pat)> {
                                    crate::runtime::Option::bind_borrowed(&take_name(tab_cap.clone(),
                                        tokens.clone()), ({
                                          let parse_capa = parse_cap.clone();
                                          Rc::new(move |a: (u64, List<Lexeme>)| -> Option<(u64,
                                            Pat)> {
                                            {
                                            let (n, more) = a.clone();
                                            if (null(more.clone())) {
                                            Option::Some((n, Pat::PRawIdent(n)))
                                            } else {
                                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            more.clone())) {
                                            crate::runtime::Option::map_option_borrowed(({
                                            Rc::new(move |aa: Pat| -> (u64, Pat) {
                                            (n, aa.clone())
                                            })
                                            }) as Rc<dyn Fn(Pat) -> (u64, Pat)>, &(*parse_capa)(tl(more.clone())))
                                            } else {
                                            Option::<(u64, Pat)>::None
                                            }
                                            }
                                            }
                                            })
                                        }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(u64,
                                        Pat)>>)
                                  })
                              }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, Pat)>>;
                            crate::runtime::Option::map_option_borrowed(({
                                  let rest_cap = rest;
                                  let p_cap = p.clone();
                                  Rc::new(move |fs: List<(u64, Pat)>| -> Pat {
                                      Pat::PStruct(PathRef::PathRef(p_cap.clone(), Option::<List<u64>>::None),
                                        Box::new(fs.clone()), rest_cap)
                                    })
                                }) as Rc<dyn Fn(List<(u64, Pat)>) -> Pat>, &ty_map_options(field,
                                if (rest) {
                                  butlast(fields.clone())
                                } else {
                                  fields.clone()
                                }))
                          }, Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                  <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                    Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                      ysb.clone()))))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                          _ => panic!("non-exhaustive match")
                        }
                      }, _ => panic!("non-exhaustive match")
                    }, _ => panic!("non-exhaustive match")
                  }, Option::Some((_, ysa)) => bind((*parse)(lhs.clone()),
                    ({
                        let ys_cap = ysa.clone();
                        let parse_cap = parse.clone();
                        Rc::new(move |p: Pat| -> Option<Pat> {
                            crate::runtime::Option::bind_borrowed(&(*parse_cap)(ys_cap.clone()),
                              ({
                                  let p_cap = p.clone();
                                  Rc::new(move |q: Pat| -> Option<Pat> {
                                      match (p_cap.clone()) {
                                        Pat::PWild => Option::<Pat>::None, Pat::PRawIdent(n) => Option::Some(Pat::PAt(Mut::Shared,
                                            Ident::Raw(n), Box::new(q.clone()))), Pat::PVar(m, n) => Option::Some(Pat::PAt(m.clone(),
                                            n.clone(), Box::new(q.clone()))), Pat::PAt(_, _, _) => Option::<Pat>::None,
                                        Pat::PLit(_) => Option::<Pat>::None, Pat::PRef(_, _) => Option::<Pat>::None,
                                        Pat::PTuple(_) => Option::<Pat>::None, Pat::PCtor(_,
                                          _) => Option::<Pat>::None, Pat::PAssocUnit(_, _, _) => Option::<Pat>::None,
                                        Pat::PStruct(_, _, _) => Option::<Pat>::None, Pat::POr(_) => Option::<Pat>::None,
                                        Pat::PRange(_, _, _) => Option::<Pat>::None
                                      }
                                    })
                                }) as Rc<dyn Fn(Pat) -> Option<Pat>>)
                          })
                      }) as Rc<dyn Fn(Pat) -> Option<Pat>>), _ => panic!("non-exhaustive match")
                }
                                    }
                                    Option::Some((Lexeme::Atom(LexKind::PunctTok, _), _)) => {
                                        let (lhs, xs) = split_plain(
                                            ty_sym(identity::<List<u8>>(List::literal(b"@"))),
                                            ts.clone(),
                                        );
                                        match (crate::Bytes::uncons(xs.clone())) {
                  Option::<(Lexeme, List<Lexeme>)>::None => match (read_path(tab.clone(),
                      ts.clone())) {
                    Option::<(List<u64>, List<Lexeme>)>::None => Option::<Pat>::None,
                    Option::Some((p, xsa)) => match (crate::Bytes::uncons(xsa.clone())) {
                      Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(Pat::PCtor(PathRef::PathRef(p.clone(),
                            Option::<List<u64>>::None), Box::new(Option::<List<Pat>>::None))),
                      Option::Some((Lexeme::Atom(lex_kind, listb), ysa)) => bind(generic_args(match ((fuel,
                              <BigInt as One>::one().clone())) {
                            (m, n) => if (m <= n) {
                              BigInt::ZERO
                            } else {
                              m - n
                            }
                          }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Atom(lex_kind,
                                listb.clone()), ysa.clone()))), ({
                            let tab_cap = tab.clone();
                            let p_cap = p.clone();
                            Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                {
                                  let (tsa, tail) = a.clone();
                                  if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                      tail.clone())) {
                                    Option::<Pat>::None
                                  } else {
                                    crate::runtime::Option::map_option_borrowed(({
                                          let ts_cap = tsa.clone();
                                          let p_capa = p_cap.clone();
                                          Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                        }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                          }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                        tl(tail.clone())))
                                  }
                                }
                              })
                          }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                      Option::Some((Lexeme::Group(Delim::Round, p0), ysa)) => {
                        let args = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                          Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                                let p_cap = p.clone();
                                Rc::new(move |a: List<Pat>| -> Pat {
                                    (*comp(({
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: Option<List<Pat>>| -> Pat {
                                            Pat::PCtor(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            Box::new(aa.clone()))
                                            })
                                          }) as Rc<dyn Fn(Option<List<Pat>>) -> Pat>, Rc::new(move |aa: List<Pat>| -> Option<List<Pat>> {
                                            Option::Some(aa.clone())
                                          }) as Rc<dyn Fn(List<Pat>) -> Option<List<Pat>>>))(a.clone())
                                  })
                              }) as Rc<dyn Fn(List<Pat>) -> Pat>, &ty_map_options(parse.clone(),
                              ty_csv(args.clone()))), Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                  <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                    Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                      ysb.clone()))))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                          _ => panic!("non-exhaustive match")
                        }
                      }, Option::Some((Lexeme::Group(Delim::Square, p0), ysa)) => {
                        let args = *p0;
                        bind(generic_args(match ((fuel, <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Square,
                                  Box::new(args.clone())), ysa.clone()))), ({
                              let tab_cap = tab.clone();
                              let p_cap = p.clone();
                              Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                  {
                                    let (tsa, tail) = a.clone();
                                    if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        tail.clone())) {
                                      Option::<Pat>::None
                                    } else {
                                      crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                          }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                          tl(tail.clone())))
                                    }
                                  }
                                })
                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>)
                      }, Option::Some((Lexeme::Group(Delim::Curly, p0), ysa)) => {
                        let args = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                          Option::<(Lexeme, List<Lexeme>)>::None => {
                            let fields = ty_csv(args.clone());
                            let rest = !null(fields.clone()) && <List<Lexeme> as Equal>::equal(last(fields.clone()),
                              identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b".."))),
                                  identity::<List<Lexeme>>(List::nil()))));
                            let field = ({
                                let parse_cap = parse.clone();
                                let tab_cap = tab.clone();
                                Rc::new(move |tokens: List<Lexeme>| -> Option<(u64, Pat)> {
                                    crate::runtime::Option::bind_borrowed(&take_name(tab_cap.clone(),
                                        tokens.clone()), ({
                                          let parse_capa = parse_cap.clone();
                                          Rc::new(move |a: (u64, List<Lexeme>)| -> Option<(u64,
                                            Pat)> {
                                            {
                                            let (n, more) = a.clone();
                                            if (null(more.clone())) {
                                            Option::Some((n, Pat::PRawIdent(n)))
                                            } else {
                                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            more.clone())) {
                                            crate::runtime::Option::map_option_borrowed(({
                                            Rc::new(move |aa: Pat| -> (u64, Pat) {
                                            (n, aa.clone())
                                            })
                                            }) as Rc<dyn Fn(Pat) -> (u64, Pat)>, &(*parse_capa)(tl(more.clone())))
                                            } else {
                                            Option::<(u64, Pat)>::None
                                            }
                                            }
                                            }
                                            })
                                        }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(u64,
                                        Pat)>>)
                                  })
                              }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, Pat)>>;
                            crate::runtime::Option::map_option_borrowed(({
                                  let rest_cap = rest;
                                  let p_cap = p.clone();
                                  Rc::new(move |fs: List<(u64, Pat)>| -> Pat {
                                      Pat::PStruct(PathRef::PathRef(p_cap.clone(), Option::<List<u64>>::None),
                                        Box::new(fs.clone()), rest_cap)
                                    })
                                }) as Rc<dyn Fn(List<(u64, Pat)>) -> Pat>, &ty_map_options(field,
                                if (rest) {
                                  butlast(fields.clone())
                                } else {
                                  fields.clone()
                                }))
                          }, Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                  <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                    Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                      ysb.clone()))))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                          _ => panic!("non-exhaustive match")
                        }
                      }, _ => panic!("non-exhaustive match")
                    }, _ => panic!("non-exhaustive match")
                  }, Option::Some((_, ysa)) => bind((*parse)(lhs.clone()),
                    ({
                        let ys_cap = ysa.clone();
                        let parse_cap = parse.clone();
                        Rc::new(move |p: Pat| -> Option<Pat> {
                            crate::runtime::Option::bind_borrowed(&(*parse_cap)(ys_cap.clone()),
                              ({
                                  let p_cap = p.clone();
                                  Rc::new(move |q: Pat| -> Option<Pat> {
                                      match (p_cap.clone()) {
                                        Pat::PWild => Option::<Pat>::None, Pat::PRawIdent(n) => Option::Some(Pat::PAt(Mut::Shared,
                                            Ident::Raw(n), Box::new(q.clone()))), Pat::PVar(m, n) => Option::Some(Pat::PAt(m.clone(),
                                            n.clone(), Box::new(q.clone()))), Pat::PAt(_, _, _) => Option::<Pat>::None,
                                        Pat::PLit(_) => Option::<Pat>::None, Pat::PRef(_, _) => Option::<Pat>::None,
                                        Pat::PTuple(_) => Option::<Pat>::None, Pat::PCtor(_,
                                          _) => Option::<Pat>::None, Pat::PAssocUnit(_, _, _) => Option::<Pat>::None,
                                        Pat::PStruct(_, _, _) => Option::<Pat>::None, Pat::POr(_) => Option::<Pat>::None,
                                        Pat::PRange(_, _, _) => Option::<Pat>::None
                                      }
                                    })
                                }) as Rc<dyn Fn(Pat) -> Option<Pat>>)
                          })
                      }) as Rc<dyn Fn(Pat) -> Option<Pat>>), _ => panic!("non-exhaustive match")
                }
                                    }
                                    Option::Some((Lexeme::Atom(LexKind::CommentTok, _), _)) => {
                                        let (lhs, xs) = split_plain(
                                            ty_sym(identity::<List<u8>>(List::literal(b"@"))),
                                            ts.clone(),
                                        );
                                        match (crate::Bytes::uncons(xs.clone())) {
                  Option::<(Lexeme, List<Lexeme>)>::None => match (read_path(tab.clone(),
                      ts.clone())) {
                    Option::<(List<u64>, List<Lexeme>)>::None => Option::<Pat>::None,
                    Option::Some((p, xsa)) => match (crate::Bytes::uncons(xsa.clone())) {
                      Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(Pat::PCtor(PathRef::PathRef(p.clone(),
                            Option::<List<u64>>::None), Box::new(Option::<List<Pat>>::None))),
                      Option::Some((Lexeme::Atom(lex_kind, listb), ysa)) => bind(generic_args(match ((fuel,
                              <BigInt as One>::one().clone())) {
                            (m, n) => if (m <= n) {
                              BigInt::ZERO
                            } else {
                              m - n
                            }
                          }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Atom(lex_kind,
                                listb.clone()), ysa.clone()))), ({
                            let tab_cap = tab.clone();
                            let p_cap = p.clone();
                            Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                {
                                  let (tsa, tail) = a.clone();
                                  if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                      tail.clone())) {
                                    Option::<Pat>::None
                                  } else {
                                    crate::runtime::Option::map_option_borrowed(({
                                          let ts_cap = tsa.clone();
                                          let p_capa = p_cap.clone();
                                          Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                        }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                          }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                        tl(tail.clone())))
                                  }
                                }
                              })
                          }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                      Option::Some((Lexeme::Group(Delim::Round, p0), ysa)) => {
                        let args = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                          Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                                let p_cap = p.clone();
                                Rc::new(move |a: List<Pat>| -> Pat {
                                    (*comp(({
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: Option<List<Pat>>| -> Pat {
                                            Pat::PCtor(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            Box::new(aa.clone()))
                                            })
                                          }) as Rc<dyn Fn(Option<List<Pat>>) -> Pat>, Rc::new(move |aa: List<Pat>| -> Option<List<Pat>> {
                                            Option::Some(aa.clone())
                                          }) as Rc<dyn Fn(List<Pat>) -> Option<List<Pat>>>))(a.clone())
                                  })
                              }) as Rc<dyn Fn(List<Pat>) -> Pat>, &ty_map_options(parse.clone(),
                              ty_csv(args.clone()))), Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                  <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                    Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                      ysb.clone()))))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                          _ => panic!("non-exhaustive match")
                        }
                      }, Option::Some((Lexeme::Group(Delim::Square, p0), ysa)) => {
                        let args = *p0;
                        bind(generic_args(match ((fuel, <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Square,
                                  Box::new(args.clone())), ysa.clone()))), ({
                              let tab_cap = tab.clone();
                              let p_cap = p.clone();
                              Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                  {
                                    let (tsa, tail) = a.clone();
                                    if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        tail.clone())) {
                                      Option::<Pat>::None
                                    } else {
                                      crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                          }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                          tl(tail.clone())))
                                    }
                                  }
                                })
                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>)
                      }, Option::Some((Lexeme::Group(Delim::Curly, p0), ysa)) => {
                        let args = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                          Option::<(Lexeme, List<Lexeme>)>::None => {
                            let fields = ty_csv(args.clone());
                            let rest = !null(fields.clone()) && <List<Lexeme> as Equal>::equal(last(fields.clone()),
                              identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b".."))),
                                  identity::<List<Lexeme>>(List::nil()))));
                            let field = ({
                                let parse_cap = parse.clone();
                                let tab_cap = tab.clone();
                                Rc::new(move |tokens: List<Lexeme>| -> Option<(u64, Pat)> {
                                    crate::runtime::Option::bind_borrowed(&take_name(tab_cap.clone(),
                                        tokens.clone()), ({
                                          let parse_capa = parse_cap.clone();
                                          Rc::new(move |a: (u64, List<Lexeme>)| -> Option<(u64,
                                            Pat)> {
                                            {
                                            let (n, more) = a.clone();
                                            if (null(more.clone())) {
                                            Option::Some((n, Pat::PRawIdent(n)))
                                            } else {
                                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            more.clone())) {
                                            crate::runtime::Option::map_option_borrowed(({
                                            Rc::new(move |aa: Pat| -> (u64, Pat) {
                                            (n, aa.clone())
                                            })
                                            }) as Rc<dyn Fn(Pat) -> (u64, Pat)>, &(*parse_capa)(tl(more.clone())))
                                            } else {
                                            Option::<(u64, Pat)>::None
                                            }
                                            }
                                            }
                                            })
                                        }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(u64,
                                        Pat)>>)
                                  })
                              }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, Pat)>>;
                            crate::runtime::Option::map_option_borrowed(({
                                  let rest_cap = rest;
                                  let p_cap = p.clone();
                                  Rc::new(move |fs: List<(u64, Pat)>| -> Pat {
                                      Pat::PStruct(PathRef::PathRef(p_cap.clone(), Option::<List<u64>>::None),
                                        Box::new(fs.clone()), rest_cap)
                                    })
                                }) as Rc<dyn Fn(List<(u64, Pat)>) -> Pat>, &ty_map_options(field,
                                if (rest) {
                                  butlast(fields.clone())
                                } else {
                                  fields.clone()
                                }))
                          }, Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                  <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                    Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                      ysb.clone()))))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                          _ => panic!("non-exhaustive match")
                        }
                      }, _ => panic!("non-exhaustive match")
                    }, _ => panic!("non-exhaustive match")
                  }, Option::Some((_, ysa)) => bind((*parse)(lhs.clone()),
                    ({
                        let ys_cap = ysa.clone();
                        let parse_cap = parse.clone();
                        Rc::new(move |p: Pat| -> Option<Pat> {
                            crate::runtime::Option::bind_borrowed(&(*parse_cap)(ys_cap.clone()),
                              ({
                                  let p_cap = p.clone();
                                  Rc::new(move |q: Pat| -> Option<Pat> {
                                      match (p_cap.clone()) {
                                        Pat::PWild => Option::<Pat>::None, Pat::PRawIdent(n) => Option::Some(Pat::PAt(Mut::Shared,
                                            Ident::Raw(n), Box::new(q.clone()))), Pat::PVar(m, n) => Option::Some(Pat::PAt(m.clone(),
                                            n.clone(), Box::new(q.clone()))), Pat::PAt(_, _, _) => Option::<Pat>::None,
                                        Pat::PLit(_) => Option::<Pat>::None, Pat::PRef(_, _) => Option::<Pat>::None,
                                        Pat::PTuple(_) => Option::<Pat>::None, Pat::PCtor(_,
                                          _) => Option::<Pat>::None, Pat::PAssocUnit(_, _, _) => Option::<Pat>::None,
                                        Pat::PStruct(_, _, _) => Option::<Pat>::None, Pat::POr(_) => Option::<Pat>::None,
                                        Pat::PRange(_, _, _) => Option::<Pat>::None
                                      }
                                    })
                                }) as Rc<dyn Fn(Pat) -> Option<Pat>>)
                          })
                      }) as Rc<dyn Fn(Pat) -> Option<Pat>>), _ => panic!("non-exhaustive match")
                }
                                    }
                                    Option::Some((Lexeme::Group(_, _), _)) => {
                                        let (lhs, xs) = split_plain(
                                            ty_sym(identity::<List<u8>>(List::literal(b"@"))),
                                            ts.clone(),
                                        );
                                        match (crate::Bytes::uncons(xs.clone())) {
                  Option::<(Lexeme, List<Lexeme>)>::None => match (read_path(tab.clone(),
                      ts.clone())) {
                    Option::<(List<u64>, List<Lexeme>)>::None => Option::<Pat>::None,
                    Option::Some((p, xsa)) => match (crate::Bytes::uncons(xsa.clone())) {
                      Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(Pat::PCtor(PathRef::PathRef(p.clone(),
                            Option::<List<u64>>::None), Box::new(Option::<List<Pat>>::None))),
                      Option::Some((Lexeme::Atom(lex_kind, listb), ysa)) => bind(generic_args(match ((fuel,
                              <BigInt as One>::one().clone())) {
                            (m, n) => if (m <= n) {
                              BigInt::ZERO
                            } else {
                              m - n
                            }
                          }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Atom(lex_kind,
                                listb.clone()), ysa.clone()))), ({
                            let tab_cap = tab.clone();
                            let p_cap = p.clone();
                            Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                {
                                  let (tsa, tail) = a.clone();
                                  if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                      tail.clone())) {
                                    Option::<Pat>::None
                                  } else {
                                    crate::runtime::Option::map_option_borrowed(({
                                          let ts_cap = tsa.clone();
                                          let p_capa = p_cap.clone();
                                          Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                        }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                          }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                        tl(tail.clone())))
                                  }
                                }
                              })
                          }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                      Option::Some((Lexeme::Group(Delim::Round, p0), ysa)) => {
                        let args = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                          Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                                let p_cap = p.clone();
                                Rc::new(move |a: List<Pat>| -> Pat {
                                    (*comp(({
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: Option<List<Pat>>| -> Pat {
                                            Pat::PCtor(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            Box::new(aa.clone()))
                                            })
                                          }) as Rc<dyn Fn(Option<List<Pat>>) -> Pat>, Rc::new(move |aa: List<Pat>| -> Option<List<Pat>> {
                                            Option::Some(aa.clone())
                                          }) as Rc<dyn Fn(List<Pat>) -> Option<List<Pat>>>))(a.clone())
                                  })
                              }) as Rc<dyn Fn(List<Pat>) -> Pat>, &ty_map_options(parse.clone(),
                              ty_csv(args.clone()))), Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                  <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                    Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                      ysb.clone()))))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                          _ => panic!("non-exhaustive match")
                        }
                      }, Option::Some((Lexeme::Group(Delim::Square, p0), ysa)) => {
                        let args = *p0;
                        bind(generic_args(match ((fuel, <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Square,
                                  Box::new(args.clone())), ysa.clone()))), ({
                              let tab_cap = tab.clone();
                              let p_cap = p.clone();
                              Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                  {
                                    let (tsa, tail) = a.clone();
                                    if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        tail.clone())) {
                                      Option::<Pat>::None
                                    } else {
                                      crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                          }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                          tl(tail.clone())))
                                    }
                                  }
                                })
                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>)
                      }, Option::Some((Lexeme::Group(Delim::Curly, p0), ysa)) => {
                        let args = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                          Option::<(Lexeme, List<Lexeme>)>::None => {
                            let fields = ty_csv(args.clone());
                            let rest = !null(fields.clone()) && <List<Lexeme> as Equal>::equal(last(fields.clone()),
                              identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b".."))),
                                  identity::<List<Lexeme>>(List::nil()))));
                            let field = ({
                                let parse_cap = parse.clone();
                                let tab_cap = tab.clone();
                                Rc::new(move |tokens: List<Lexeme>| -> Option<(u64, Pat)> {
                                    crate::runtime::Option::bind_borrowed(&take_name(tab_cap.clone(),
                                        tokens.clone()), ({
                                          let parse_capa = parse_cap.clone();
                                          Rc::new(move |a: (u64, List<Lexeme>)| -> Option<(u64,
                                            Pat)> {
                                            {
                                            let (n, more) = a.clone();
                                            if (null(more.clone())) {
                                            Option::Some((n, Pat::PRawIdent(n)))
                                            } else {
                                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            more.clone())) {
                                            crate::runtime::Option::map_option_borrowed(({
                                            Rc::new(move |aa: Pat| -> (u64, Pat) {
                                            (n, aa.clone())
                                            })
                                            }) as Rc<dyn Fn(Pat) -> (u64, Pat)>, &(*parse_capa)(tl(more.clone())))
                                            } else {
                                            Option::<(u64, Pat)>::None
                                            }
                                            }
                                            }
                                            })
                                        }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(u64,
                                        Pat)>>)
                                  })
                              }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, Pat)>>;
                            crate::runtime::Option::map_option_borrowed(({
                                  let rest_cap = rest;
                                  let p_cap = p.clone();
                                  Rc::new(move |fs: List<(u64, Pat)>| -> Pat {
                                      Pat::PStruct(PathRef::PathRef(p_cap.clone(), Option::<List<u64>>::None),
                                        Box::new(fs.clone()), rest_cap)
                                    })
                                }) as Rc<dyn Fn(List<(u64, Pat)>) -> Pat>, &ty_map_options(field,
                                if (rest) {
                                  butlast(fields.clone())
                                } else {
                                  fields.clone()
                                }))
                          }, Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                  <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                    Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                      ysb.clone()))))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                          _ => panic!("non-exhaustive match")
                        }
                      }, _ => panic!("non-exhaustive match")
                    }, _ => panic!("non-exhaustive match")
                  }, Option::Some((_, ysa)) => bind((*parse)(lhs.clone()),
                    ({
                        let ys_cap = ysa.clone();
                        let parse_cap = parse.clone();
                        Rc::new(move |p: Pat| -> Option<Pat> {
                            crate::runtime::Option::bind_borrowed(&(*parse_cap)(ys_cap.clone()),
                              ({
                                  let p_cap = p.clone();
                                  Rc::new(move |q: Pat| -> Option<Pat> {
                                      match (p_cap.clone()) {
                                        Pat::PWild => Option::<Pat>::None, Pat::PRawIdent(n) => Option::Some(Pat::PAt(Mut::Shared,
                                            Ident::Raw(n), Box::new(q.clone()))), Pat::PVar(m, n) => Option::Some(Pat::PAt(m.clone(),
                                            n.clone(), Box::new(q.clone()))), Pat::PAt(_, _, _) => Option::<Pat>::None,
                                        Pat::PLit(_) => Option::<Pat>::None, Pat::PRef(_, _) => Option::<Pat>::None,
                                        Pat::PTuple(_) => Option::<Pat>::None, Pat::PCtor(_,
                                          _) => Option::<Pat>::None, Pat::PAssocUnit(_, _, _) => Option::<Pat>::None,
                                        Pat::PStruct(_, _, _) => Option::<Pat>::None, Pat::POr(_) => Option::<Pat>::None,
                                        Pat::PRange(_, _, _) => Option::<Pat>::None
                                      }
                                    })
                                }) as Rc<dyn Fn(Pat) -> Option<Pat>>)
                          })
                      }) as Rc<dyn Fn(Pat) -> Option<Pat>>), _ => panic!("non-exhaustive match")
                }
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((Lexeme::Atom(LexKind::LiteralTok, s), ys)) => {
                                match (crate::Bytes::uncons(ys.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        crate::runtime::Option::map_option_borrowed(
                                            Rc::new(move |a: Lit| -> Pat { Pat::PLit(a.clone()) })
                                                as Rc<dyn Fn(Lit) -> Pat>,
                                            &read_lit(Lexeme::Atom(LexKind::LiteralTok, s.clone())),
                                        )
                                    }
                                    Option::Some((_, _)) => {
                                        let (lhs, xs) = split_plain(
                                            ty_sym(identity::<List<u8>>(List::literal(b"@"))),
                                            ts.clone(),
                                        );
                                        match (crate::Bytes::uncons(xs.clone())) {
                  Option::<(Lexeme, List<Lexeme>)>::None => match (read_path(tab.clone(),
                      ts.clone())) {
                    Option::<(List<u64>, List<Lexeme>)>::None => Option::<Pat>::None,
                    Option::Some((p, xsa)) => match (crate::Bytes::uncons(xsa.clone())) {
                      Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(Pat::PCtor(PathRef::PathRef(p.clone(),
                            Option::<List<u64>>::None), Box::new(Option::<List<Pat>>::None))),
                      Option::Some((Lexeme::Atom(lex_kind, listb), ysa)) => bind(generic_args(match ((fuel,
                              <BigInt as One>::one().clone())) {
                            (m, n) => if (m <= n) {
                              BigInt::ZERO
                            } else {
                              m - n
                            }
                          }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Atom(lex_kind,
                                listb.clone()), ysa.clone()))), ({
                            let tab_cap = tab.clone();
                            let p_cap = p.clone();
                            Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                {
                                  let (tsa, tail) = a.clone();
                                  if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                      tail.clone())) {
                                    Option::<Pat>::None
                                  } else {
                                    crate::runtime::Option::map_option_borrowed(({
                                          let ts_cap = tsa.clone();
                                          let p_capa = p_cap.clone();
                                          Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                        }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                          }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                        tl(tail.clone())))
                                  }
                                }
                              })
                          }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                      Option::Some((Lexeme::Group(Delim::Round, p0), ysa)) => {
                        let args = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                          Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                                let p_cap = p.clone();
                                Rc::new(move |a: List<Pat>| -> Pat {
                                    (*comp(({
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: Option<List<Pat>>| -> Pat {
                                            Pat::PCtor(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            Box::new(aa.clone()))
                                            })
                                          }) as Rc<dyn Fn(Option<List<Pat>>) -> Pat>, Rc::new(move |aa: List<Pat>| -> Option<List<Pat>> {
                                            Option::Some(aa.clone())
                                          }) as Rc<dyn Fn(List<Pat>) -> Option<List<Pat>>>))(a.clone())
                                  })
                              }) as Rc<dyn Fn(List<Pat>) -> Pat>, &ty_map_options(parse.clone(),
                              ty_csv(args.clone()))), Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                  <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                    Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                      ysb.clone()))))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                          _ => panic!("non-exhaustive match")
                        }
                      }, Option::Some((Lexeme::Group(Delim::Square, p0), ysa)) => {
                        let args = *p0;
                        bind(generic_args(match ((fuel, <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Square,
                                  Box::new(args.clone())), ysa.clone()))), ({
                              let tab_cap = tab.clone();
                              let p_cap = p.clone();
                              Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                  {
                                    let (tsa, tail) = a.clone();
                                    if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        tail.clone())) {
                                      Option::<Pat>::None
                                    } else {
                                      crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                          }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                          tl(tail.clone())))
                                    }
                                  }
                                })
                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>)
                      }, Option::Some((Lexeme::Group(Delim::Curly, p0), ysa)) => {
                        let args = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                          Option::<(Lexeme, List<Lexeme>)>::None => {
                            let fields = ty_csv(args.clone());
                            let rest = !null(fields.clone()) && <List<Lexeme> as Equal>::equal(last(fields.clone()),
                              identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b".."))),
                                  identity::<List<Lexeme>>(List::nil()))));
                            let field = ({
                                let parse_cap = parse.clone();
                                let tab_cap = tab.clone();
                                Rc::new(move |tokens: List<Lexeme>| -> Option<(u64, Pat)> {
                                    crate::runtime::Option::bind_borrowed(&take_name(tab_cap.clone(),
                                        tokens.clone()), ({
                                          let parse_capa = parse_cap.clone();
                                          Rc::new(move |a: (u64, List<Lexeme>)| -> Option<(u64,
                                            Pat)> {
                                            {
                                            let (n, more) = a.clone();
                                            if (null(more.clone())) {
                                            Option::Some((n, Pat::PRawIdent(n)))
                                            } else {
                                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            more.clone())) {
                                            crate::runtime::Option::map_option_borrowed(({
                                            Rc::new(move |aa: Pat| -> (u64, Pat) {
                                            (n, aa.clone())
                                            })
                                            }) as Rc<dyn Fn(Pat) -> (u64, Pat)>, &(*parse_capa)(tl(more.clone())))
                                            } else {
                                            Option::<(u64, Pat)>::None
                                            }
                                            }
                                            }
                                            })
                                        }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(u64,
                                        Pat)>>)
                                  })
                              }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, Pat)>>;
                            crate::runtime::Option::map_option_borrowed(({
                                  let rest_cap = rest;
                                  let p_cap = p.clone();
                                  Rc::new(move |fs: List<(u64, Pat)>| -> Pat {
                                      Pat::PStruct(PathRef::PathRef(p_cap.clone(), Option::<List<u64>>::None),
                                        Box::new(fs.clone()), rest_cap)
                                    })
                                }) as Rc<dyn Fn(List<(u64, Pat)>) -> Pat>, &ty_map_options(field,
                                if (rest) {
                                  butlast(fields.clone())
                                } else {
                                  fields.clone()
                                }))
                          }, Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                  <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                    Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                      ysb.clone()))))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                          _ => panic!("non-exhaustive match")
                        }
                      }, _ => panic!("non-exhaustive match")
                    }, _ => panic!("non-exhaustive match")
                  }, Option::Some((_, ysa)) => bind((*parse)(lhs.clone()),
                    ({
                        let ys_cap = ysa.clone();
                        let parse_cap = parse.clone();
                        Rc::new(move |p: Pat| -> Option<Pat> {
                            crate::runtime::Option::bind_borrowed(&(*parse_cap)(ys_cap.clone()),
                              ({
                                  let p_cap = p.clone();
                                  Rc::new(move |q: Pat| -> Option<Pat> {
                                      match (p_cap.clone()) {
                                        Pat::PWild => Option::<Pat>::None, Pat::PRawIdent(n) => Option::Some(Pat::PAt(Mut::Shared,
                                            Ident::Raw(n), Box::new(q.clone()))), Pat::PVar(m, n) => Option::Some(Pat::PAt(m.clone(),
                                            n.clone(), Box::new(q.clone()))), Pat::PAt(_, _, _) => Option::<Pat>::None,
                                        Pat::PLit(_) => Option::<Pat>::None, Pat::PRef(_, _) => Option::<Pat>::None,
                                        Pat::PTuple(_) => Option::<Pat>::None, Pat::PCtor(_,
                                          _) => Option::<Pat>::None, Pat::PAssocUnit(_, _, _) => Option::<Pat>::None,
                                        Pat::PStruct(_, _, _) => Option::<Pat>::None, Pat::POr(_) => Option::<Pat>::None,
                                        Pat::PRange(_, _, _) => Option::<Pat>::None
                                      }
                                    })
                                }) as Rc<dyn Fn(Pat) -> Option<Pat>>)
                          })
                      }) as Rc<dyn Fn(Pat) -> Option<Pat>>), _ => panic!("non-exhaustive match")
                }
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((Lexeme::Atom(LexKind::PunctTok, s), ys)) => {
                                if (crate::Bytes::text_equal(
                                    s.clone(),
                                    identity::<List<u8>>(List::literal(b"&")),
                                )) {
                                    {
                                        let (m, more) = take_mut(ys.clone());
                                        crate::runtime::Option::map_option_borrowed(
                                            ({
                                                Rc::new(move |a: Pat| -> Pat {
                                                    Pat::PRef(m.clone(), Box::new(a.clone()))
                                                })
                                            })
                                                as Rc<dyn Fn(Pat) -> Pat>,
                                            &(*parse)(more.clone()),
                                        )
                                    }
                                } else {
                                    if (crate::Bytes::text_equal(
                                        s.clone(),
                                        identity::<List<u8>>(List::literal(b"-")),
                                    )) {
                                        crate::runtime::Option::map_option_borrowed(
                                            Rc::new(move |a: Lit| -> Pat { Pat::PLit(a.clone()) })
                                                as Rc<dyn Fn(Lit) -> Pat>,
                                            &read_pattern_integer(ts.clone()),
                                        )
                                    } else {
                                        Option::<Pat>::None
                                    }
                                }
                            }
                            Option::Some((Lexeme::Atom(LexKind::CommentTok, s), ys)) => {
                                match (crate::Bytes::uncons(ys.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        crate::runtime::Option::map_option_borrowed(
                                            Rc::new(move |a: Lit| -> Pat { Pat::PLit(a.clone()) })
                                                as Rc<dyn Fn(Lit) -> Pat>,
                                            &read_lit(Lexeme::Atom(LexKind::CommentTok, s.clone())),
                                        )
                                    }
                                    Option::Some((_, _)) => {
                                        let (lhs, xs) = split_plain(
                                            ty_sym(identity::<List<u8>>(List::literal(b"@"))),
                                            ts.clone(),
                                        );
                                        match (crate::Bytes::uncons(xs.clone())) {
                  Option::<(Lexeme, List<Lexeme>)>::None => match (read_path(tab.clone(),
                      ts.clone())) {
                    Option::<(List<u64>, List<Lexeme>)>::None => Option::<Pat>::None,
                    Option::Some((p, xsa)) => match (crate::Bytes::uncons(xsa.clone())) {
                      Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(Pat::PCtor(PathRef::PathRef(p.clone(),
                            Option::<List<u64>>::None), Box::new(Option::<List<Pat>>::None))),
                      Option::Some((Lexeme::Atom(lex_kind, listb), ysa)) => bind(generic_args(match ((fuel,
                              <BigInt as One>::one().clone())) {
                            (m, n) => if (m <= n) {
                              BigInt::ZERO
                            } else {
                              m - n
                            }
                          }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Atom(lex_kind,
                                listb.clone()), ysa.clone()))), ({
                            let tab_cap = tab.clone();
                            let p_cap = p.clone();
                            Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                {
                                  let (tsa, tail) = a.clone();
                                  if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                      tail.clone())) {
                                    Option::<Pat>::None
                                  } else {
                                    crate::runtime::Option::map_option_borrowed(({
                                          let ts_cap = tsa.clone();
                                          let p_capa = p_cap.clone();
                                          Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                        }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                          }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                        tl(tail.clone())))
                                  }
                                }
                              })
                          }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                      Option::Some((Lexeme::Group(Delim::Round, p0), ysa)) => {
                        let args = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                          Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                                let p_cap = p.clone();
                                Rc::new(move |a: List<Pat>| -> Pat {
                                    (*comp(({
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: Option<List<Pat>>| -> Pat {
                                            Pat::PCtor(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            Box::new(aa.clone()))
                                            })
                                          }) as Rc<dyn Fn(Option<List<Pat>>) -> Pat>, Rc::new(move |aa: List<Pat>| -> Option<List<Pat>> {
                                            Option::Some(aa.clone())
                                          }) as Rc<dyn Fn(List<Pat>) -> Option<List<Pat>>>))(a.clone())
                                  })
                              }) as Rc<dyn Fn(List<Pat>) -> Pat>, &ty_map_options(parse.clone(),
                              ty_csv(args.clone()))), Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                  <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                    Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                      ysb.clone()))))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                          _ => panic!("non-exhaustive match")
                        }
                      }, Option::Some((Lexeme::Group(Delim::Square, p0), ysa)) => {
                        let args = *p0;
                        bind(generic_args(match ((fuel, <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Square,
                                  Box::new(args.clone())), ysa.clone()))), ({
                              let tab_cap = tab.clone();
                              let p_cap = p.clone();
                              Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                  {
                                    let (tsa, tail) = a.clone();
                                    if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        tail.clone())) {
                                      Option::<Pat>::None
                                    } else {
                                      crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                          }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                          tl(tail.clone())))
                                    }
                                  }
                                })
                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>)
                      }, Option::Some((Lexeme::Group(Delim::Curly, p0), ysa)) => {
                        let args = *p0;
                        match (crate::Bytes::uncons(ysa.clone())) {
                          Option::<(Lexeme, List<Lexeme>)>::None => {
                            let fields = ty_csv(args.clone());
                            let rest = !null(fields.clone()) && <List<Lexeme> as Equal>::equal(last(fields.clone()),
                              identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b".."))),
                                  identity::<List<Lexeme>>(List::nil()))));
                            let field = ({
                                let parse_cap = parse.clone();
                                let tab_cap = tab.clone();
                                Rc::new(move |tokens: List<Lexeme>| -> Option<(u64, Pat)> {
                                    crate::runtime::Option::bind_borrowed(&take_name(tab_cap.clone(),
                                        tokens.clone()), ({
                                          let parse_capa = parse_cap.clone();
                                          Rc::new(move |a: (u64, List<Lexeme>)| -> Option<(u64,
                                            Pat)> {
                                            {
                                            let (n, more) = a.clone();
                                            if (null(more.clone())) {
                                            Option::Some((n, Pat::PRawIdent(n)))
                                            } else {
                                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            more.clone())) {
                                            crate::runtime::Option::map_option_borrowed(({
                                            Rc::new(move |aa: Pat| -> (u64, Pat) {
                                            (n, aa.clone())
                                            })
                                            }) as Rc<dyn Fn(Pat) -> (u64, Pat)>, &(*parse_capa)(tl(more.clone())))
                                            } else {
                                            Option::<(u64, Pat)>::None
                                            }
                                            }
                                            }
                                            })
                                        }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(u64,
                                        Pat)>>)
                                  })
                              }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, Pat)>>;
                            crate::runtime::Option::map_option_borrowed(({
                                  let rest_cap = rest;
                                  let p_cap = p.clone();
                                  Rc::new(move |fs: List<(u64, Pat)>| -> Pat {
                                      Pat::PStruct(PathRef::PathRef(p_cap.clone(), Option::<List<u64>>::None),
                                        Box::new(fs.clone()), rest_cap)
                                    })
                                }) as Rc<dyn Fn(List<(u64, Pat)>) -> Pat>, &ty_map_options(field,
                                if (rest) {
                                  butlast(fields.clone())
                                } else {
                                  fields.clone()
                                }))
                          }, Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                  <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                    Box::new(args.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                      ysb.clone()))))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                          _ => panic!("non-exhaustive match")
                        }
                      }, _ => panic!("non-exhaustive match")
                    }, _ => panic!("non-exhaustive match")
                  }, Option::Some((_, ysa)) => bind((*parse)(lhs.clone()),
                    ({
                        let ys_cap = ysa.clone();
                        let parse_cap = parse.clone();
                        Rc::new(move |p: Pat| -> Option<Pat> {
                            crate::runtime::Option::bind_borrowed(&(*parse_cap)(ys_cap.clone()),
                              ({
                                  let p_cap = p.clone();
                                  Rc::new(move |q: Pat| -> Option<Pat> {
                                      match (p_cap.clone()) {
                                        Pat::PWild => Option::<Pat>::None, Pat::PRawIdent(n) => Option::Some(Pat::PAt(Mut::Shared,
                                            Ident::Raw(n), Box::new(q.clone()))), Pat::PVar(m, n) => Option::Some(Pat::PAt(m.clone(),
                                            n.clone(), Box::new(q.clone()))), Pat::PAt(_, _, _) => Option::<Pat>::None,
                                        Pat::PLit(_) => Option::<Pat>::None, Pat::PRef(_, _) => Option::<Pat>::None,
                                        Pat::PTuple(_) => Option::<Pat>::None, Pat::PCtor(_,
                                          _) => Option::<Pat>::None, Pat::PAssocUnit(_, _, _) => Option::<Pat>::None,
                                        Pat::PStruct(_, _, _) => Option::<Pat>::None, Pat::POr(_) => Option::<Pat>::None,
                                        Pat::PRange(_, _, _) => Option::<Pat>::None
                                      }
                                    })
                                }) as Rc<dyn Fn(Pat) -> Option<Pat>>)
                          })
                      }) as Rc<dyn Fn(Pat) -> Option<Pat>>), _ => panic!("non-exhaustive match")
                }
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((Lexeme::Group(Delim::Round, p0), ys)) => {
                                let args = *p0;
                                match (crate::Bytes::uncons(ys.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        match (crate::Bytes::uncons(args.clone())) {
                                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                                Option::Some(Pat::PLit(Lit::LUnit))
                                            }
                                            Option::Some((_, _)) => {
                                                if (<List<List<Lexeme>> as Equal>::equal(
                                                    ty_parts(
                                                        ty_sym(identity::<List<u8>>(
                                                            List::literal(b","),
                                                        )),
                                                        args.clone(),
                                                    ),
                                                    identity::<List<List<Lexeme>>>(List::cons(
                                                        args.clone(),
                                                        identity::<List<List<Lexeme>>>(List::nil()),
                                                    )),
                                                )) {
                                                    (*parse)(args.clone())
                                                } else {
                                                    crate::runtime::Option::map_option_borrowed(
                                                        Rc::new(move |a: List<Pat>| -> Pat {
                                                            Pat::PTuple(Box::new(a.clone()))
                                                        })
                                                            as Rc<dyn Fn(List<Pat>) -> Pat>,
                                                        &ty_map_options(
                                                            parse.clone(),
                                                            ty_csv(args.clone()),
                                                        ),
                                                    )
                                                }
                                            }
                                            _ => panic!("non-exhaustive match"),
                                        }
                                    }
                                    Option::Some((_, _)) => {
                                        let (lhs, xs) = split_plain(
                                            ty_sym(identity::<List<u8>>(List::literal(b"@"))),
                                            ts.clone(),
                                        );
                                        match (crate::Bytes::uncons(xs.clone())) {
                    Option::<(Lexeme, List<Lexeme>)>::None => match (read_path(tab.clone(),
                        ts.clone())) {
                      Option::<(List<u64>, List<Lexeme>)>::None => Option::<Pat>::None,
                      Option::Some((p, xsa)) => match (crate::Bytes::uncons(xsa.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(Pat::PCtor(PathRef::PathRef(p.clone(),
                              Option::<List<u64>>::None), Box::new(Option::<List<Pat>>::None))),
                        Option::Some((Lexeme::Atom(lex_kind, listb), ysa)) => bind(generic_args(match ((fuel,
                                <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Atom(lex_kind,
                                  listb.clone()), ysa.clone()))), ({
                              let tab_cap = tab.clone();
                              let p_cap = p.clone();
                              Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                  {
                                    let (tsa, tail) = a.clone();
                                    if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        tail.clone())) {
                                      Option::<Pat>::None
                                    } else {
                                      crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                          }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                          tl(tail.clone())))
                                    }
                                  }
                                })
                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                        Option::Some((Lexeme::Group(Delim::Round, p0), ysa)) => {
                          let argsa = *p0;
                          match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                                  let p_cap = p.clone();
                                  Rc::new(move |a: List<Pat>| -> Pat {
                                      (*comp(({
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: Option<List<Pat>>| -> Pat {
                                            Pat::PCtor(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            Box::new(aa.clone()))
                                            })
                                            }) as Rc<dyn Fn(Option<List<Pat>>) -> Pat>, Rc::new(move |aa: List<Pat>| -> Option<List<Pat>> {
                                            Option::Some(aa.clone())
                                            }) as Rc<dyn Fn(List<Pat>) -> Option<List<Pat>>>))(a.clone())
                                    })
                                }) as Rc<dyn Fn(List<Pat>) -> Pat>, &ty_map_options(parse.clone(),
                                ty_csv(argsa.clone()))), Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                    <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                      Box::new(argsa.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                        ysb.clone()))))), ({
                                  let tab_cap = tab.clone();
                                  let p_cap = p.clone();
                                  Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                      {
                                        let (tsa, tail) = a.clone();
                                        if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            tail.clone())) {
                                          Option::<Pat>::None
                                        } else {
                                          crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                        }
                                      }
                                    })
                                }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                            _ => panic!("non-exhaustive match")
                          }
                        }, Option::Some((Lexeme::Group(Delim::Square, p0), ysa)) => {
                          let argsa = *p0;
                          bind(generic_args(match ((fuel, <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Square,
                                    Box::new(argsa.clone())), ysa.clone()))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>)
                        }, Option::Some((Lexeme::Group(Delim::Curly, p0), ysa)) => {
                          let argsa = *p0;
                          match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                              let fields = ty_csv(argsa.clone());
                              let rest = !null(fields.clone()) && <List<Lexeme> as Equal>::equal(last(fields.clone()),
                                identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b".."))),
                                    identity::<List<Lexeme>>(List::nil()))));
                              let field = ({
                                  let parse_cap = parse.clone();
                                  let tab_cap = tab.clone();
                                  Rc::new(move |tokens: List<Lexeme>| -> Option<(u64, Pat)> {
                                      crate::runtime::Option::bind_borrowed(&take_name(tab_cap.clone(),
                                          tokens.clone()), ({
                                            let parse_capa = parse_cap.clone();
                                            Rc::new(move |a: (u64, List<Lexeme>)| -> Option<(u64,
                                            Pat)> {
                                            {
                                            let (n, more) = a.clone();
                                            if (null(more.clone())) {
                                            Option::Some((n, Pat::PRawIdent(n)))
                                            } else {
                                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            more.clone())) {
                                            crate::runtime::Option::map_option_borrowed(({
                                            Rc::new(move |aa: Pat| -> (u64, Pat) {
                                            (n, aa.clone())
                                            })
                                            }) as Rc<dyn Fn(Pat) -> (u64, Pat)>, &(*parse_capa)(tl(more.clone())))
                                            } else {
                                            Option::<(u64, Pat)>::None
                                            }
                                            }
                                            }
                                            })
                                          }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(u64,
                                          Pat)>>)
                                    })
                                }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, Pat)>>;
                              crate::runtime::Option::map_option_borrowed(({
                                    let rest_cap = rest;
                                    let p_cap = p.clone();
                                    Rc::new(move |fs: List<(u64, Pat)>| -> Pat {
                                        Pat::PStruct(PathRef::PathRef(p_cap.clone(), Option::<List<u64>>::None),
                                          Box::new(fs.clone()), rest_cap)
                                      })
                                  }) as Rc<dyn Fn(List<(u64, Pat)>) -> Pat>, &ty_map_options(field,
                                  if (rest) {
                                    butlast(fields.clone())
                                  } else {
                                    fields.clone()
                                  }))
                            }, Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                    <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                      Box::new(argsa.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                        ysb.clone()))))), ({
                                  let tab_cap = tab.clone();
                                  let p_cap = p.clone();
                                  Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                      {
                                        let (tsa, tail) = a.clone();
                                        if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            tail.clone())) {
                                          Option::<Pat>::None
                                        } else {
                                          crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                        }
                                      }
                                    })
                                }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                            _ => panic!("non-exhaustive match")
                          }
                        }, _ => panic!("non-exhaustive match")
                      }, _ => panic!("non-exhaustive match")
                    }, Option::Some((_, ysa)) => bind((*parse)(lhs.clone()),
                      ({
                          let ys_cap = ysa.clone();
                          let parse_cap = parse.clone();
                          Rc::new(move |p: Pat| -> Option<Pat> {
                              crate::runtime::Option::bind_borrowed(&(*parse_cap)(ys_cap.clone()),
                                ({
                                    let p_cap = p.clone();
                                    Rc::new(move |q: Pat| -> Option<Pat> {
                                        match (p_cap.clone()) {
                                          Pat::PWild => Option::<Pat>::None, Pat::PRawIdent(n) => Option::Some(Pat::PAt(Mut::Shared,
                                            Ident::Raw(n), Box::new(q.clone()))), Pat::PVar(m, n) => Option::Some(Pat::PAt(m.clone(),
                                            n.clone(), Box::new(q.clone()))), Pat::PAt(_, _, _) => Option::<Pat>::None,
                                          Pat::PLit(_) => Option::<Pat>::None, Pat::PRef(_, _) => Option::<Pat>::None,
                                          Pat::PTuple(_) => Option::<Pat>::None, Pat::PCtor(_,
                                            _) => Option::<Pat>::None, Pat::PAssocUnit(_, _, _) => Option::<Pat>::None,
                                          Pat::PStruct(_, _, _) => Option::<Pat>::None, Pat::POr(_) => Option::<Pat>::None,
                                          Pat::PRange(_, _, _) => Option::<Pat>::None
                                        }
                                      })
                                  }) as Rc<dyn Fn(Pat) -> Option<Pat>>)
                            })
                        }) as Rc<dyn Fn(Pat) -> Option<Pat>>), _ => panic!("non-exhaustive match")
                  }
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((Lexeme::Group(Delim::Square, p0), ys)) => {
                                let args = *p0;
                                match (crate::Bytes::uncons(ys.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        crate::runtime::Option::map_option_borrowed(
                                            Rc::new(move |a: Lit| -> Pat { Pat::PLit(a.clone()) })
                                                as Rc<dyn Fn(Lit) -> Pat>,
                                            &read_lit(Lexeme::Group(
                                                Delim::Square,
                                                Box::new(args.clone()),
                                            )),
                                        )
                                    }
                                    Option::Some((_, _)) => {
                                        let (lhs, xs) = split_plain(
                                            ty_sym(identity::<List<u8>>(List::literal(b"@"))),
                                            ts.clone(),
                                        );
                                        match (crate::Bytes::uncons(xs.clone())) {
                    Option::<(Lexeme, List<Lexeme>)>::None => match (read_path(tab.clone(),
                        ts.clone())) {
                      Option::<(List<u64>, List<Lexeme>)>::None => Option::<Pat>::None,
                      Option::Some((p, xsa)) => match (crate::Bytes::uncons(xsa.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(Pat::PCtor(PathRef::PathRef(p.clone(),
                              Option::<List<u64>>::None), Box::new(Option::<List<Pat>>::None))),
                        Option::Some((Lexeme::Atom(lex_kind, listb), ysa)) => bind(generic_args(match ((fuel,
                                <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Atom(lex_kind,
                                  listb.clone()), ysa.clone()))), ({
                              let tab_cap = tab.clone();
                              let p_cap = p.clone();
                              Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                  {
                                    let (tsa, tail) = a.clone();
                                    if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        tail.clone())) {
                                      Option::<Pat>::None
                                    } else {
                                      crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                          }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                          tl(tail.clone())))
                                    }
                                  }
                                })
                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                        Option::Some((Lexeme::Group(Delim::Round, p0), ysa)) => {
                          let argsa = *p0;
                          match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                                  let p_cap = p.clone();
                                  Rc::new(move |a: List<Pat>| -> Pat {
                                      (*comp(({
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: Option<List<Pat>>| -> Pat {
                                            Pat::PCtor(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            Box::new(aa.clone()))
                                            })
                                            }) as Rc<dyn Fn(Option<List<Pat>>) -> Pat>, Rc::new(move |aa: List<Pat>| -> Option<List<Pat>> {
                                            Option::Some(aa.clone())
                                            }) as Rc<dyn Fn(List<Pat>) -> Option<List<Pat>>>))(a.clone())
                                    })
                                }) as Rc<dyn Fn(List<Pat>) -> Pat>, &ty_map_options(parse.clone(),
                                ty_csv(argsa.clone()))), Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                    <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                      Box::new(argsa.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                        ysb.clone()))))), ({
                                  let tab_cap = tab.clone();
                                  let p_cap = p.clone();
                                  Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                      {
                                        let (tsa, tail) = a.clone();
                                        if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            tail.clone())) {
                                          Option::<Pat>::None
                                        } else {
                                          crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                        }
                                      }
                                    })
                                }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                            _ => panic!("non-exhaustive match")
                          }
                        }, Option::Some((Lexeme::Group(Delim::Square, p0), ysa)) => {
                          let argsa = *p0;
                          bind(generic_args(match ((fuel, <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Square,
                                    Box::new(argsa.clone())), ysa.clone()))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>)
                        }, Option::Some((Lexeme::Group(Delim::Curly, p0), ysa)) => {
                          let argsa = *p0;
                          match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                              let fields = ty_csv(argsa.clone());
                              let rest = !null(fields.clone()) && <List<Lexeme> as Equal>::equal(last(fields.clone()),
                                identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b".."))),
                                    identity::<List<Lexeme>>(List::nil()))));
                              let field = ({
                                  let parse_cap = parse.clone();
                                  let tab_cap = tab.clone();
                                  Rc::new(move |tokens: List<Lexeme>| -> Option<(u64, Pat)> {
                                      crate::runtime::Option::bind_borrowed(&take_name(tab_cap.clone(),
                                          tokens.clone()), ({
                                            let parse_capa = parse_cap.clone();
                                            Rc::new(move |a: (u64, List<Lexeme>)| -> Option<(u64,
                                            Pat)> {
                                            {
                                            let (n, more) = a.clone();
                                            if (null(more.clone())) {
                                            Option::Some((n, Pat::PRawIdent(n)))
                                            } else {
                                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            more.clone())) {
                                            crate::runtime::Option::map_option_borrowed(({
                                            Rc::new(move |aa: Pat| -> (u64, Pat) {
                                            (n, aa.clone())
                                            })
                                            }) as Rc<dyn Fn(Pat) -> (u64, Pat)>, &(*parse_capa)(tl(more.clone())))
                                            } else {
                                            Option::<(u64, Pat)>::None
                                            }
                                            }
                                            }
                                            })
                                          }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(u64,
                                          Pat)>>)
                                    })
                                }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, Pat)>>;
                              crate::runtime::Option::map_option_borrowed(({
                                    let rest_cap = rest;
                                    let p_cap = p.clone();
                                    Rc::new(move |fs: List<(u64, Pat)>| -> Pat {
                                        Pat::PStruct(PathRef::PathRef(p_cap.clone(), Option::<List<u64>>::None),
                                          Box::new(fs.clone()), rest_cap)
                                      })
                                  }) as Rc<dyn Fn(List<(u64, Pat)>) -> Pat>, &ty_map_options(field,
                                  if (rest) {
                                    butlast(fields.clone())
                                  } else {
                                    fields.clone()
                                  }))
                            }, Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                    <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                      Box::new(argsa.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                        ysb.clone()))))), ({
                                  let tab_cap = tab.clone();
                                  let p_cap = p.clone();
                                  Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                      {
                                        let (tsa, tail) = a.clone();
                                        if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            tail.clone())) {
                                          Option::<Pat>::None
                                        } else {
                                          crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                        }
                                      }
                                    })
                                }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                            _ => panic!("non-exhaustive match")
                          }
                        }, _ => panic!("non-exhaustive match")
                      }, _ => panic!("non-exhaustive match")
                    }, Option::Some((_, ysa)) => bind((*parse)(lhs.clone()),
                      ({
                          let ys_cap = ysa.clone();
                          let parse_cap = parse.clone();
                          Rc::new(move |p: Pat| -> Option<Pat> {
                              crate::runtime::Option::bind_borrowed(&(*parse_cap)(ys_cap.clone()),
                                ({
                                    let p_cap = p.clone();
                                    Rc::new(move |q: Pat| -> Option<Pat> {
                                        match (p_cap.clone()) {
                                          Pat::PWild => Option::<Pat>::None, Pat::PRawIdent(n) => Option::Some(Pat::PAt(Mut::Shared,
                                            Ident::Raw(n), Box::new(q.clone()))), Pat::PVar(m, n) => Option::Some(Pat::PAt(m.clone(),
                                            n.clone(), Box::new(q.clone()))), Pat::PAt(_, _, _) => Option::<Pat>::None,
                                          Pat::PLit(_) => Option::<Pat>::None, Pat::PRef(_, _) => Option::<Pat>::None,
                                          Pat::PTuple(_) => Option::<Pat>::None, Pat::PCtor(_,
                                            _) => Option::<Pat>::None, Pat::PAssocUnit(_, _, _) => Option::<Pat>::None,
                                          Pat::PStruct(_, _, _) => Option::<Pat>::None, Pat::POr(_) => Option::<Pat>::None,
                                          Pat::PRange(_, _, _) => Option::<Pat>::None
                                        }
                                      })
                                  }) as Rc<dyn Fn(Pat) -> Option<Pat>>)
                            })
                        }) as Rc<dyn Fn(Pat) -> Option<Pat>>), _ => panic!("non-exhaustive match")
                  }
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((Lexeme::Group(Delim::Curly, p0), ys)) => {
                                let args = *p0;
                                match (crate::Bytes::uncons(ys.clone())) {
                                    Option::<(Lexeme, List<Lexeme>)>::None => {
                                        crate::runtime::Option::map_option_borrowed(
                                            Rc::new(move |a: Lit| -> Pat { Pat::PLit(a.clone()) })
                                                as Rc<dyn Fn(Lit) -> Pat>,
                                            &read_lit(Lexeme::Group(
                                                Delim::Curly,
                                                Box::new(args.clone()),
                                            )),
                                        )
                                    }
                                    Option::Some((_, _)) => {
                                        let (lhs, xs) = split_plain(
                                            ty_sym(identity::<List<u8>>(List::literal(b"@"))),
                                            ts.clone(),
                                        );
                                        match (crate::Bytes::uncons(xs.clone())) {
                    Option::<(Lexeme, List<Lexeme>)>::None => match (read_path(tab.clone(),
                        ts.clone())) {
                      Option::<(List<u64>, List<Lexeme>)>::None => Option::<Pat>::None,
                      Option::Some((p, xsa)) => match (crate::Bytes::uncons(xsa.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => Option::Some(Pat::PCtor(PathRef::PathRef(p.clone(),
                              Option::<List<u64>>::None), Box::new(Option::<List<Pat>>::None))),
                        Option::Some((Lexeme::Atom(lex_kind, listb), ysa)) => bind(generic_args(match ((fuel,
                                <BigInt as One>::one().clone())) {
                              (m, n) => if (m <= n) {
                                BigInt::ZERO
                              } else {
                                m - n
                              }
                            }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Atom(lex_kind,
                                  listb.clone()), ysa.clone()))), ({
                              let tab_cap = tab.clone();
                              let p_cap = p.clone();
                              Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                  {
                                    let (tsa, tail) = a.clone();
                                    if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                        tail.clone())) {
                                      Option::<Pat>::None
                                    } else {
                                      crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                          }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                          tl(tail.clone())))
                                    }
                                  }
                                })
                            }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                        Option::Some((Lexeme::Group(Delim::Round, p0), ysa)) => {
                          let argsa = *p0;
                          match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => crate::runtime::Option::map_option_borrowed(({
                                  let p_cap = p.clone();
                                  Rc::new(move |a: List<Pat>| -> Pat {
                                      (*comp(({
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: Option<List<Pat>>| -> Pat {
                                            Pat::PCtor(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            Box::new(aa.clone()))
                                            })
                                            }) as Rc<dyn Fn(Option<List<Pat>>) -> Pat>, Rc::new(move |aa: List<Pat>| -> Option<List<Pat>> {
                                            Option::Some(aa.clone())
                                            }) as Rc<dyn Fn(List<Pat>) -> Option<List<Pat>>>))(a.clone())
                                    })
                                }) as Rc<dyn Fn(List<Pat>) -> Pat>, &ty_map_options(parse.clone(),
                                ty_csv(argsa.clone()))), Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                    <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Round,
                                      Box::new(argsa.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                        ysb.clone()))))), ({
                                  let tab_cap = tab.clone();
                                  let p_cap = p.clone();
                                  Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                      {
                                        let (tsa, tail) = a.clone();
                                        if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            tail.clone())) {
                                          Option::<Pat>::None
                                        } else {
                                          crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                        }
                                      }
                                    })
                                }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                            _ => panic!("non-exhaustive match")
                          }
                        }, Option::Some((Lexeme::Group(Delim::Square, p0), ysa)) => {
                          let argsa = *p0;
                          bind(generic_args(match ((fuel, <BigInt as One>::one().clone())) {
                                (m, n) => if (m <= n) {
                                  BigInt::ZERO
                                } else {
                                  m - n
                                }
                              }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Square,
                                    Box::new(argsa.clone())), ysa.clone()))), ({
                                let tab_cap = tab.clone();
                                let p_cap = p.clone();
                                Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                    {
                                      let (tsa, tail) = a.clone();
                                      if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                          tail.clone())) {
                                        Option::<Pat>::None
                                      } else {
                                        crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                      }
                                    }
                                  })
                              }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>)
                        }, Option::Some((Lexeme::Group(Delim::Curly, p0), ysa)) => {
                          let argsa = *p0;
                          match (crate::Bytes::uncons(ysa.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                              let fields = ty_csv(argsa.clone());
                              let rest = !null(fields.clone()) && <List<Lexeme> as Equal>::equal(last(fields.clone()),
                                identity::<List<Lexeme>>(List::cons(ty_sym(identity::<List<u8>>(List::literal(b".."))),
                                    identity::<List<Lexeme>>(List::nil()))));
                              let field = ({
                                  let parse_cap = parse.clone();
                                  let tab_cap = tab.clone();
                                  Rc::new(move |tokens: List<Lexeme>| -> Option<(u64, Pat)> {
                                      crate::runtime::Option::bind_borrowed(&take_name(tab_cap.clone(),
                                          tokens.clone()), ({
                                            let parse_capa = parse_cap.clone();
                                            Rc::new(move |a: (u64, List<Lexeme>)| -> Option<(u64,
                                            Pat)> {
                                            {
                                            let (n, more) = a.clone();
                                            if (null(more.clone())) {
                                            Option::Some((n, Pat::PRawIdent(n)))
                                            } else {
                                            if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                            more.clone())) {
                                            crate::runtime::Option::map_option_borrowed(({
                                            Rc::new(move |aa: Pat| -> (u64, Pat) {
                                            (n, aa.clone())
                                            })
                                            }) as Rc<dyn Fn(Pat) -> (u64, Pat)>, &(*parse_capa)(tl(more.clone())))
                                            } else {
                                            Option::<(u64, Pat)>::None
                                            }
                                            }
                                            }
                                            })
                                          }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(u64,
                                          Pat)>>)
                                    })
                                }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, Pat)>>;
                              crate::runtime::Option::map_option_borrowed(({
                                    let rest_cap = rest;
                                    let p_cap = p.clone();
                                    Rc::new(move |fs: List<(u64, Pat)>| -> Pat {
                                        Pat::PStruct(PathRef::PathRef(p_cap.clone(), Option::<List<u64>>::None),
                                          Box::new(fs.clone()), rest_cap)
                                      })
                                  }) as Rc<dyn Fn(List<(u64, Pat)>) -> Pat>, &ty_map_options(field,
                                  if (rest) {
                                    butlast(fields.clone())
                                  } else {
                                    fields.clone()
                                  }))
                            }, Option::Some((y, ysb)) => bind(generic_args(match ((fuel,
                                    <BigInt as One>::one().clone())) {
                                  (m, n) => if (m <= n) {
                                    BigInt::ZERO
                                  } else {
                                    m - n
                                  }
                                }, tab.clone(), identity::<List<Lexeme>>(List::cons(Lexeme::Group(Delim::Curly,
                                      Box::new(argsa.clone())), identity::<List<Lexeme>>(List::cons(y.clone(),
                                        ysb.clone()))))), ({
                                  let tab_cap = tab.clone();
                                  let p_cap = p.clone();
                                  Rc::new(move |a: (List<Ty>, List<Lexeme>)| -> Option<Pat> {
                                      {
                                        let (tsa, tail) = a.clone();
                                        if (null(tsa.clone()) || !ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"::"))),
                                            tail.clone())) {
                                          Option::<Pat>::None
                                        } else {
                                          crate::runtime::Option::map_option_borrowed(({
                                            let ts_cap = tsa.clone();
                                            let p_capa = p_cap.clone();
                                            Rc::new(move |aa: u64| -> Pat {
                                            Pat::PAssocUnit(PathRef::PathRef(p_capa.clone(), Option::<List<u64>>::None),
                                            ts_cap.clone(), aa)
                                            })
                                            }) as Rc<dyn Fn(u64) -> Pat>, &whole(({
                                            let tab_capa = tab_cap.clone();
                                            Rc::new(move |aa: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                            take_name(tab_capa.clone(), aa.clone())
                                            })
                                            }) as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                                            tl(tail.clone())))
                                        }
                                      }
                                    })
                                }) as Rc<dyn Fn((List<Ty>, List<Lexeme>)) -> Option<Pat>>),
                            _ => panic!("non-exhaustive match")
                          }
                        }, _ => panic!("non-exhaustive match")
                      }, _ => panic!("non-exhaustive match")
                    }, Option::Some((_, ysa)) => bind((*parse)(lhs.clone()),
                      ({
                          let ys_cap = ysa.clone();
                          let parse_cap = parse.clone();
                          Rc::new(move |p: Pat| -> Option<Pat> {
                              crate::runtime::Option::bind_borrowed(&(*parse_cap)(ys_cap.clone()),
                                ({
                                    let p_cap = p.clone();
                                    Rc::new(move |q: Pat| -> Option<Pat> {
                                        match (p_cap.clone()) {
                                          Pat::PWild => Option::<Pat>::None, Pat::PRawIdent(n) => Option::Some(Pat::PAt(Mut::Shared,
                                            Ident::Raw(n), Box::new(q.clone()))), Pat::PVar(m, n) => Option::Some(Pat::PAt(m.clone(),
                                            n.clone(), Box::new(q.clone()))), Pat::PAt(_, _, _) => Option::<Pat>::None,
                                          Pat::PLit(_) => Option::<Pat>::None, Pat::PRef(_, _) => Option::<Pat>::None,
                                          Pat::PTuple(_) => Option::<Pat>::None, Pat::PCtor(_,
                                            _) => Option::<Pat>::None, Pat::PAssocUnit(_, _, _) => Option::<Pat>::None,
                                          Pat::PStruct(_, _, _) => Option::<Pat>::None, Pat::POr(_) => Option::<Pat>::None,
                                          Pat::PRange(_, _, _) => Option::<Pat>::None
                                        }
                                      })
                                  }) as Rc<dyn Fn(Pat) -> Option<Pat>>)
                            })
                        }) as Rc<dyn Fn(Pat) -> Option<Pat>>), _ => panic!("non-exhaustive match")
                  }
                                    }
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            _ => panic!("non-exhaustive match"),
                        }
                    }
                    Option::Some(a) => Option::Some(a.clone()),
                    _ => panic!("non-exhaustive match"),
                }
            }
        }
    }
}

pub fn read_param(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<(Pat, Ty)> {
    match (crate::Bytes::uncons(ty_parts(
        ty_sym(identity::<List<u8>>(List::literal(b":"))),
        ts.clone(),
    ))) {
        Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => Option::<(Pat, Ty)>::None,
        Option::Some((y, ys)) => {
            match (crate::Bytes::uncons(ys.clone())) {
                Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => Option::<(Pat, Ty)>::None,
                Option::Some((ya, ysa)) => match (crate::Bytes::uncons(ysa.clone())) {
                    Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => bind(
                        read_pattern(fuel.clone(), tab.clone(), y.clone()),
                        ({
                            let ya_cap = ya.clone();
                            let tab_cap = tab.clone();
                            Rc::new(move |lhs: Pat| -> Option<(Pat, Ty)> {
                                crate::runtime::Option::bind_borrowed(
                                    &whole(
                                        ({
                                            let tab_capa = tab_cap.clone();
                                            let fuel_capa = fuel.clone();
                                            Rc::new(move |a: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                              read_type(fuel_capa.clone(), tab_capa.clone(), a.clone())
                            })
                                        })
                                            as Rc<
                                                dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>,
                                            >,
                                        ya_cap.clone(),
                                    ),
                                    ({
                                        let lhs_cap = lhs.clone();
                                        Rc::new(move |rhs: Ty| -> Option<(Pat, Ty)> {
                                            Option::Some((lhs_cap.clone(), rhs.clone()))
                                        })
                                    })
                                        as Rc<dyn Fn(Ty) -> Option<(Pat, Ty)>>,
                                )
                            })
                        }) as Rc<dyn Fn(Pat) -> Option<(Pat, Ty)>>,
                    ),
                    Option::Some((_, _)) => Option::<(Pat, Ty)>::None,
                    _ => panic!("non-exhaustive match"),
                },
                _ => panic!("non-exhaustive match"),
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_bounds(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<List<Bound>> {
    ty_map_options(
        ({
            let tab_cap = tab.clone();
            Rc::new(move |a: List<Lexeme>| -> Option<Bound> {
                read_bound(fuel.clone(), tab_cap.clone(), a.clone())
            })
        }) as Rc<dyn Fn(List<Lexeme>) -> Option<Bound>>,
        ty_parts(
            ty_sym(identity::<List<u8>>(List::literal(b"+"))),
            ts.clone(),
        ),
    )
}

pub fn read_where_pred(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<Wpred> {
    match (crate::Bytes::uncons(ty_parts(
        ty_sym(identity::<List<u8>>(List::literal(b":"))),
        ts.clone(),
    ))) {
        Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => Option::<Wpred>::None,
        Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
            Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => Option::<Wpred>::None,
            Option::Some((ya, ysa)) => match (crate::Bytes::uncons(ysa.clone())) {
                Option::<(List<Lexeme>, List<List<Lexeme>>)>::None => {
                    match (crate::Bytes::uncons(y.clone())) {
                        Option::<(Lexeme, List<Lexeme>)>::None => bind(
                            whole(
                                ({
                                    let tab_cap = tab.clone();
                                    let fuel_cap = fuel.clone();
                                    Rc::new(move |a: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                                        read_type(fuel_cap.clone(), tab_cap.clone(), a.clone())
                                    })
                                })
                                    as Rc<dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>>,
                                y.clone(),
                            ),
                            ({
                                let ya_cap = ya.clone();
                                let tab_cap = tab.clone();
                                Rc::new(move |t: Ty| -> Option<Wpred> {
                                    crate::runtime::Option::map_option_borrowed(
                                        ({
                                            let t_cap = t.clone();
                                            Rc::new(move |a: List<Bound>| -> Wpred {
                                                Wpred::WType(t_cap.clone(), a.clone())
                                            })
                                        })
                                            as Rc<dyn Fn(List<Bound>) -> Wpred>,
                                        &read_bounds(fuel.clone(), tab_cap.clone(), ya_cap.clone()),
                                    )
                                })
                            }) as Rc<dyn Fn(Ty) -> Option<Wpred>>,
                        ),
                        Option::Some((yb, ysb)) => match (crate::Bytes::uncons(ysb.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => {
                                match (read_lifetime(tab.clone(), yb.clone())) {
                                    Option::<Lt>::None => bind(
                                        whole(
                                            ({
                                                let tab_cap = tab.clone();
                                                let fuel_cap = fuel.clone();
                                                Rc::new(move |a: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                          read_type(fuel_cap.clone(), tab_cap.clone(), a.clone())
                        })
                                            })
                                                as Rc<
                                                    dyn Fn(
                                                        List<Lexeme>,
                                                    )
                                                        -> Option<(Ty, List<Lexeme>)>,
                                                >,
                                            y.clone(),
                                        ),
                                        ({
                                            let ya_cap = ya.clone();
                                            let tab_cap = tab.clone();
                                            Rc::new(move |t: Ty| -> Option<Wpred> {
                                                crate::runtime::Option::map_option_borrowed(
                                                    ({
                                                        let t_cap = t.clone();
                                                        Rc::new(move |a: List<Bound>| -> Wpred {
                                                            Wpred::WType(t_cap.clone(), a.clone())
                                                        })
                                                    })
                                                        as Rc<dyn Fn(List<Bound>) -> Wpred>,
                                                    &read_bounds(
                                                        fuel.clone(),
                                                        tab_cap.clone(),
                                                        ya_cap.clone(),
                                                    ),
                                                )
                                            })
                                        })
                                            as Rc<dyn Fn(Ty) -> Option<Wpred>>,
                                    ),
                                    Option::Some(l) => crate::runtime::Option::map_option_borrowed(
                                        ({
                                            Rc::new(move |a: List<Lt>| -> Wpred {
                                                Wpred::WLifetime(l.clone(), a.clone())
                                            })
                                        })
                                            as Rc<dyn Fn(List<Lt>) -> Wpred>,
                                        &ty_map_options(
                                            ({
                                                let tab_cap = tab.clone();
                                                Rc::new(move |xs: List<Lexeme>| -> Option<Lt> {
                                                    match (crate::Bytes::uncons(xs.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => Option::<Lt>::None,
                            Option::Some((yc, ysc)) => match (crate::Bytes::uncons(ysc.clone())) {
                              Option::<(Lexeme, List<Lexeme>)>::None => read_lifetime(tab_cap.clone(),
                                yc.clone()), Option::Some((_, _)) => Option::<Lt>::None,
                              _ => panic!("non-exhaustive match")
                            }, _ => panic!("non-exhaustive match")
                          }
                                                })
                                            })
                                                as Rc<dyn Fn(List<Lexeme>) -> Option<Lt>>,
                                            ty_parts(
                                                ty_sym(identity::<List<u8>>(List::literal(b"+"))),
                                                ya.clone(),
                                            ),
                                        ),
                                    ),
                                    _ => panic!("non-exhaustive match"),
                                }
                            }
                            Option::Some((_, _)) => {
                                bind(
                                    whole(
                                        ({
                                            let tab_cap = tab.clone();
                                            let fuel_cap = fuel.clone();
                                            Rc::new(move |a: List<Lexeme>| -> Option<(Ty, List<Lexeme>)> {
                        read_type(fuel_cap.clone(), tab_cap.clone(), a.clone())
                      })
                                        })
                                            as Rc<
                                                dyn Fn(List<Lexeme>) -> Option<(Ty, List<Lexeme>)>,
                                            >,
                                        y.clone(),
                                    ),
                                    ({
                                        let ya_cap = ya.clone();
                                        let tab_cap = tab.clone();
                                        Rc::new(move |t: Ty| -> Option<Wpred> {
                                            crate::runtime::Option::map_option_borrowed(
                                                ({
                                                    let t_cap = t.clone();
                                                    Rc::new(move |a: List<Bound>| -> Wpred {
                                                        Wpred::WType(t_cap.clone(), a.clone())
                                                    })
                                                })
                                                    as Rc<dyn Fn(List<Bound>) -> Wpred>,
                                                &read_bounds(
                                                    fuel.clone(),
                                                    tab_cap.clone(),
                                                    ya_cap.clone(),
                                                ),
                                            )
                                        })
                                    })
                                        as Rc<dyn Fn(Ty) -> Option<Wpred>>,
                                )
                            }
                            _ => panic!("non-exhaustive match"),
                        },
                        _ => panic!("non-exhaustive match"),
                    }
                }
                Option::Some((_, _)) => Option::<Wpred>::None,
                _ => panic!("non-exhaustive match"),
            },
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn token_name(x: List<u8>) -> Lexeme {
    Lexeme::Atom(LexKind::NameTok, x.clone())
}

pub fn read_where(
    fuel: BigInt,
    tab: Symtab,
    ts: List<Lexeme>,
) -> Option<(List<Wpred>, List<Lexeme>)> {
    if (ty_starts(
        token_name(identity::<List<u8>>(List::literal(b"where"))),
        ts.clone(),
    )) {
        match ((
            take_while(
                Rc::new(move |a: Lexeme| -> bool {
                    (*comp(
                        Rc::new(move |aa: bool| -> bool { !aa }) as Rc<dyn Fn(bool) -> bool>,
                        Rc::new(move |aa: Lexeme| -> bool {
                            crate::parser::header_end_borrowed(&aa.clone())
                        }) as Rc<dyn Fn(Lexeme) -> bool>,
                    ))(a.clone())
                }) as Rc<dyn Fn(Lexeme) -> bool>,
                tl(ts.clone()),
            ),
            drop_while(
                Rc::new(move |a: Lexeme| -> bool {
                    (*comp(
                        Rc::new(move |aa: bool| -> bool { !aa }) as Rc<dyn Fn(bool) -> bool>,
                        Rc::new(move |aa: Lexeme| -> bool {
                            crate::parser::header_end_borrowed(&aa.clone())
                        }) as Rc<dyn Fn(Lexeme) -> bool>,
                    ))(a.clone())
                }) as Rc<dyn Fn(Lexeme) -> bool>,
                tl(ts.clone()),
            ),
        )) {
            (body, rest) => crate::runtime::Option::bind_borrowed(
                &ty_map_options(
                    ({
                        let tab_cap = tab.clone();
                        Rc::new(move |a: List<Lexeme>| -> Option<Wpred> {
                            read_where_pred(fuel.clone(), tab_cap.clone(), a.clone())
                        })
                    }) as Rc<dyn Fn(List<Lexeme>) -> Option<Wpred>>,
                    ty_csv(body.clone()),
                ),
                ({
                    let rest_cap = rest.clone();
                    Rc::new(
                        move |ws: List<Wpred>| -> Option<(List<Wpred>, List<Lexeme>)> {
                            if (null(ws.clone())) {
                                Option::<(List<Wpred>, List<Lexeme>)>::None
                            } else {
                                Option::Some((ws.clone(), rest_cap.clone()))
                            }
                        },
                    )
                })
                    as Rc<dyn Fn(List<Wpred>) -> Option<(List<Wpred>, List<Lexeme>)>>,
            ),
            _ => panic!("non-exhaustive match"),
        }
    } else {
        Option::Some((identity::<List<Wpred>>(List::nil()), ts.clone()))
    }
}

pub fn after_token(t: Lexeme, ts: List<Lexeme>) -> Option<List<Lexeme>> {
    if (ty_starts(t.clone(), ts.clone())) {
        Option::Some(tl(ts.clone()))
    } else {
        Option::<List<Lexeme>>::None
    }
}

pub fn read_gparam(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<Gparam> {
    match (crate::Bytes::uncons(ts.clone())) {
        Option::<(Lexeme, List<Lexeme>)>::None => bind(
            take_name(tab.clone(), ts.clone()),
            ({
                let tab_cap = tab.clone();
                Rc::new(move |a: (u64, List<Lexeme>)| -> Option<Gparam> {
                    {
                        let (n, rest) = a.clone();
                        crate::runtime::Option::bind_borrowed(
                            &after_token(
                                ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                rest.clone(),
                            ),
                            ({
                                let tab_capa = tab_cap.clone();
                                let fuel_capa = fuel.clone();
                                Rc::new(move |rhs: List<Lexeme>| -> Option<Gparam> {
                                    crate::runtime::Option::map_option_borrowed(
                                        ({
                                            Rc::new(move |aa: List<Bound>| -> Gparam {
                                                Gparam::GPType(n, aa.clone())
                                            })
                                        })
                                            as Rc<dyn Fn(List<Bound>) -> Gparam>,
                                        &read_bounds(
                                            fuel_capa.clone(),
                                            tab_capa.clone(),
                                            rhs.clone(),
                                        ),
                                    )
                                })
                            })
                                as Rc<dyn Fn(List<Lexeme>) -> Option<Gparam>>,
                        )
                    }
                })
            }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<Gparam>>,
        ),
        Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
            Option::<(Lexeme, List<Lexeme>)>::None => match (read_lifetime(tab.clone(), y.clone()))
            {
                Option::<Lt>::None => crate::runtime::Option::map_option_borrowed(
                    Rc::new(move |n: u64| -> Gparam {
                        Gparam::GPType(n, identity::<List<Bound>>(List::nil()))
                    }) as Rc<dyn Fn(u64) -> Gparam>,
                    &whole(
                        ({
                            let tab_cap = tab.clone();
                            Rc::new(move |a: List<Lexeme>| -> Option<(u64, List<Lexeme>)> {
                                take_name(tab_cap.clone(), a.clone())
                            })
                        })
                            as Rc<dyn Fn(List<Lexeme>) -> Option<(u64, List<Lexeme>)>>,
                        ts.clone(),
                    ),
                ),
                Option::Some(l) => Option::Some(Gparam::GPLifetime(l)),
                _ => panic!("non-exhaustive match"),
            },
            Option::Some((_, _)) => bind(
                take_name(tab.clone(), ts.clone()),
                ({
                    let tab_cap = tab.clone();
                    Rc::new(move |a: (u64, List<Lexeme>)| -> Option<Gparam> {
                        {
                            let (n, rest) = a.clone();
                            crate::runtime::Option::bind_borrowed(
                                &after_token(
                                    ty_sym(identity::<List<u8>>(List::literal(b":"))),
                                    rest.clone(),
                                ),
                                ({
                                    let tab_capa = tab_cap.clone();
                                    let fuel_capa = fuel.clone();
                                    Rc::new(move |rhs: List<Lexeme>| -> Option<Gparam> {
                                        crate::runtime::Option::map_option_borrowed(
                                            ({
                                                Rc::new(move |aa: List<Bound>| -> Gparam {
                                                    Gparam::GPType(n, aa.clone())
                                                })
                                            })
                                                as Rc<dyn Fn(List<Bound>) -> Gparam>,
                                            &read_bounds(
                                                fuel_capa.clone(),
                                                tab_capa.clone(),
                                                rhs.clone(),
                                            ),
                                        )
                                    })
                                })
                                    as Rc<dyn Fn(List<Lexeme>) -> Option<Gparam>>,
                            )
                        }
                    })
                }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<Gparam>>,
            ),
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn read_generics(
    fuel: BigInt,
    tab: Symtab,
    ts: List<Lexeme>,
) -> Option<(List<Gparam>, List<Lexeme>)> {
    if (ty_starts(
        ty_sym(identity::<List<u8>>(List::literal(b"<"))),
        ts.clone(),
    )) {
        crate::runtime::Option::bind_borrowed(
            &ty_open_angles(ts.clone()),
            ({
                let tab_cap = tab.clone();
                Rc::new(
                    move |a: (List<Lexeme>, List<Lexeme>)| -> Option<(List<Gparam>, List<Lexeme>)> {
                        {
                            let (args, rest) = a.clone();
                            crate::runtime::Option::bind_borrowed(
                                &ty_map_options(
                                    ({
                                        let tab_capa = tab_cap.clone();
                                        let fuel_capa = fuel.clone();
                                        Rc::new(move |aa: List<Lexeme>| -> Option<Gparam> {
                                            read_gparam(
                                                fuel_capa.clone(),
                                                tab_capa.clone(),
                                                aa.clone(),
                                            )
                                        })
                                    })
                                        as Rc<dyn Fn(List<Lexeme>) -> Option<Gparam>>,
                                    ty_csv(args.clone()),
                                ),
                                ({
                                    let rest_cap = rest.clone();
                                    Rc::new(move |gs: List<Gparam>| -> Option<(List<Gparam>,
                          List<Lexeme>)> {
                          Option::Some((gs.clone(), rest_cap.clone()))
                        })
                                })
                                    as Rc<
                                        dyn Fn(
                                            List<Gparam>,
                                        )
                                            -> Option<(List<Gparam>, List<Lexeme>)>,
                                    >,
                            )
                        }
                    },
                )
            })
                as Rc<dyn Fn((List<Lexeme>, List<Lexeme>)) -> Option<(List<Gparam>, List<Lexeme>)>>,
        )
    } else {
        Option::Some((identity::<List<Gparam>>(List::nil()), ts.clone()))
    }
}

pub fn read_fn_sig(fuel: BigInt, tab: Symtab, ts: List<Lexeme>) -> Option<(FnSig, List<Lexeme>)> {
    bind(
        take_name(tab.clone(), ts.clone()),
        ({
            let tab_cap = tab.clone();
            Rc::new(
                move |a: (u64, List<Lexeme>)| -> Option<(FnSig, List<Lexeme>)> {
                    {
                        let (n, rest) = a.clone();
                        bind(
                            read_generics(fuel.clone(), tab_cap.clone(), rest.clone()),
                            ({
                                let n_cap = n;
                                let tab_capa = tab_cap.clone();
                                let fuel_capa = fuel.clone();
                                Rc::new(move |aa: (List<Gparam>, List<Lexeme>)| -> Option<(FnSig,
                        List<Lexeme>)> {
                        {
                          let (ps, xs) = aa.clone();
                          match (crate::Bytes::uncons(xs.clone())) {
                            Option::<(Lexeme, List<Lexeme>)>::None => Option::<(FnSig,
                              List<Lexeme>)>::None, Option::Some((Lexeme::Atom(_, _),
                                _)) => Option::<(FnSig, List<Lexeme>)>::None, Option::Some((Lexeme::Group(Delim::Round,
                                  p0), ys)) => {
                              let args = *p0;
                              bind(ty_map_options(({
                                      let tab_capb = tab_capa.clone();
                                      let fuel_capb = fuel_capa.clone();
                                      Rc::new(move |ab: List<Lexeme>| -> Option<(Pat, Ty)> {
                                          read_param(fuel_capb.clone(), tab_capb.clone(), ab.clone())
                                        })
                                    }) as Rc<dyn Fn(List<Lexeme>) -> Option<(Pat, Ty)>>,
                                  ty_csv(args.clone())), ({
                                    let ps_cap = ps.clone();
                                    let n_capa = n_cap;
                                    let tab_capb = tab_capa.clone();
                                    let fuel_capb = fuel_capa.clone();
                                    let ys_cap = ys.clone();
                                    Rc::new(move |params: List<(Pat, Ty)>| -> Option<(FnSig,
                                        List<Lexeme>)> {
                                        bind(if (ty_starts(ty_sym(identity::<List<u8>>(List::literal(b"->"))),
                                            ys_cap.clone())) {
                                            crate::runtime::Option::map_option_borrowed(Rc::new(move |ab: (Ty,
                                            List<Lexeme>)| -> (Option<Ty>, List<Lexeme>) {
                                            apfst(Rc::new(move |ac: Ty| -> Option<Ty> {
                                            Option::Some(ac.clone())
                                            }) as Rc<dyn Fn(Ty) -> Option<Ty>>, ab.clone())
                                            }) as Rc<dyn Fn((Ty, List<Lexeme>)) -> (Option<Ty>, List<Lexeme>)>,
                                            &read_type(fuel_capb.clone(), tab_capb.clone(), tl(ys_cap.clone())))
                                          } else {
                                            Option::Some((Option::<Ty>::None, ys_cap.clone()))
                                          }, ({
                                            let params_cap = params.clone();
                                            let ps_capa = ps_cap.clone();
                                            let n_capb = n_capa;
                                            let tab_capc = tab_capb.clone();
                                            let fuel_capc = fuel_capb.clone();
                                            Rc::new(move |ab: (Option<Ty>, List<Lexeme>)| -> Option<(FnSig,
                                            List<Lexeme>)> {
                                            {
                                            let (ret, suffix) = ab.clone();
                                            crate::runtime::Option::bind_borrowed(&read_where(fuel_capc.clone(),
                                            tab_capc.clone(), suffix.clone()), ({
                                            let ret_cap = ret.clone();
                                            let params_capa = params_cap.clone();
                                            let ps_capb = ps_capa.clone();
                                            Rc::new(move |ac: (List<Wpred>, List<Lexeme>)| -> Option<(FnSig,
                                            List<Lexeme>)> {
                                            {
                                            let (ws, enda) = ac.clone();
                                            Option::Some((FnSig::FnSig(n_capb, ps_capb.clone(), params_capa.clone(),
                                            ret_cap.clone(), ws.clone()), enda.clone()))
                                            }
                                            })
                                            }) as Rc<dyn Fn((List<Wpred>, List<Lexeme>)) -> Option<(FnSig,
                                            List<Lexeme>)>>)
                                            }
                                            })
                                            }) as Rc<dyn Fn((Option<Ty>, List<Lexeme>)) -> Option<(FnSig,
                                            List<Lexeme>)>>)
                                      })
                                  }) as Rc<dyn Fn(List<(Pat, Ty)>) -> Option<(FnSig, List<Lexeme>)>>)
                            }, Option::Some((Lexeme::Group(Delim::Square, _), _)) => Option::<(FnSig,
                              List<Lexeme>)>::None, Option::Some((Lexeme::Group(Delim::Curly,
                                  _), _)) => Option::<(FnSig, List<Lexeme>)>::None, _ => panic!("non-exhaustive match")
                          }
                        }
                      })
                            })
                                as Rc<
                                    dyn Fn(
                                        (List<Gparam>, List<Lexeme>),
                                    )
                                        -> Option<(FnSig, List<Lexeme>)>,
                                >,
                        )
                    }
                },
            )
        }) as Rc<dyn Fn((u64, List<Lexeme>)) -> Option<(FnSig, List<Lexeme>)>>,
    )
}

#[derive(Clone)]
pub enum LexKind {
    NameTok,
    LiteralTok,
    PunctTok,
    CommentTok,
}

pub fn equal_lex_kind(x0: LexKind, x1: LexKind) -> bool {
    crate::parser::equal_lex_kind_borrowed(&x0, &x1)
}

pub(crate) fn equal_lex_kind_borrowed(x0: &LexKind, x1: &LexKind) -> bool {
    match ((x0, x1)) {
        (LexKind::PunctTok, LexKind::CommentTok) => false,
        (LexKind::CommentTok, LexKind::PunctTok) => false,
        (LexKind::LiteralTok, LexKind::CommentTok) => false,
        (LexKind::CommentTok, LexKind::LiteralTok) => false,
        (LexKind::LiteralTok, LexKind::PunctTok) => false,
        (LexKind::PunctTok, LexKind::LiteralTok) => false,
        (LexKind::NameTok, LexKind::CommentTok) => false,
        (LexKind::CommentTok, LexKind::NameTok) => false,
        (LexKind::NameTok, LexKind::PunctTok) => false,
        (LexKind::PunctTok, LexKind::NameTok) => false,
        (LexKind::NameTok, LexKind::LiteralTok) => false,
        (LexKind::LiteralTok, LexKind::NameTok) => false,
        (LexKind::CommentTok, LexKind::CommentTok) => true,
        (LexKind::PunctTok, LexKind::PunctTok) => true,
        (LexKind::LiteralTok, LexKind::LiteralTok) => true,
        (LexKind::NameTok, LexKind::NameTok) => true,
    }
}

#[derive(Clone)]
pub enum Delim {
    Round,
    Square,
    Curly,
}

pub fn equal_delim(x0: Delim, x1: Delim) -> bool {
    crate::parser::equal_delim_borrowed(&x0, &x1)
}

pub(crate) fn equal_delim_borrowed(x0: &Delim, x1: &Delim) -> bool {
    match ((x0, x1)) {
        (Delim::Square, Delim::Curly) => false,
        (Delim::Curly, Delim::Square) => false,
        (Delim::Round, Delim::Curly) => false,
        (Delim::Curly, Delim::Round) => false,
        (Delim::Round, Delim::Square) => false,
        (Delim::Square, Delim::Round) => false,
        (Delim::Curly, Delim::Curly) => true,
        (Delim::Square, Delim::Square) => true,
        (Delim::Round, Delim::Round) => true,
    }
}

#[derive(Clone)]
pub enum Lexeme {
    Atom(LexKind, List<u8>),
    Group(Delim, Box<List<Lexeme>>),
}

impl Equal for Lexeme {
    fn equal(x0: Lexeme, x1: Lexeme) -> bool {
        match ((x0, x1)) {
            (Lexeme::Atom(_, _), Lexeme::Group(_, _)) => false,
            (Lexeme::Group(_, _), Lexeme::Atom(_, _)) => false,
            (Lexeme::Group(x21, p0), Lexeme::Group(y21, p1)) => {
                let x22 = *p0;
                let y22 = *p1;
                equal_delim(x21, y21) && <List<Lexeme> as Equal>::equal(x22.clone(), y22.clone())
            }
            (Lexeme::Atom(x11, x12), Lexeme::Atom(y11, y12)) => {
                equal_lex_kind(x11, y11) && crate::Bytes::text_equal(x12.clone(), y12.clone())
            }
        }
    }
}

pub fn lx_name_start(c: u8) -> bool {
    member(
        identity::<List<u8>>(List::literal(
            b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_",
        )),
        c,
    )
}

pub fn lx_starts<A>(x1ba: Rc<dyn Fn(A) -> bool>, xa: List<A>) -> bool
where
    A: Clone + 'static,
{
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(A, List<A>)>::None => false,
        Option::Some((y, _)) => (*x1ba)(y.clone()),
        _ => panic!("non-exhaustive match"),
    }
}

pub fn lx_no_suffix(part: (List<u8>, List<u8>)) -> Option<(List<u8>, List<u8>)> {
    if (lx_starts(
        Rc::new(move |a: u8| -> bool { lx_name_start(a) }) as Rc<dyn Fn(u8) -> bool>,
        crate::runtime::Product_Type::snd_borrowed(&part.clone()),
    )) {
        Option::<(List<u8>, List<u8>)>::None
    } else {
        Option::Some(part.clone())
    }
}

pub fn lx_hex_value(c: u8) -> BigInt {
    if (member(identity::<List<u8>>(List::literal(b"ABCDEF")), c)) {
        (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[10]).clone()) {
            k => {
                if (k <= BigInt::ZERO) {
                    BigInt::ZERO
                } else {
                    k
                }
            }
        }) + crate::Bytes::text_length(take_while(
            ({ Rc::new(move |y: u8| -> bool { c != y }) }) as Rc<dyn Fn(u8) -> bool>,
            identity::<List<u8>>(List::literal(b"ABCDEF")),
        ))
    } else {
        crate::Bytes::text_length(take_while(
            ({ Rc::new(move |y: u8| -> bool { c != y }) }) as Rc<dyn Fn(u8) -> bool>,
            identity::<List<u8>>(List::literal(b"0123456789abcdef")),
        ))
    }
}

pub fn lx_digit(c: u8) -> bool {
    member(identity::<List<u8>>(List::literal(b"0123456789")), c)
}

pub fn lx_hex(c: u8) -> bool {
    lx_digit(c) || member(identity::<List<u8>>(List::literal(b"abcdefABCDEF")), c)
}

pub fn lx_scalar_escape(ds: List<u8>) -> bool {
    let n = foldl(
        Rc::new(move |v: BigInt, c: u8| -> BigInt {
            v * (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[16]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            }) + lx_hex_value(c)
        }) as Rc<dyn Fn(BigInt, u8) -> BigInt>,
        BigInt::ZERO,
        filter(
            Rc::new(move |a: u8| -> bool { lx_hex(a) }) as Rc<dyn Fn(u8) -> bool>,
            ds.clone(),
        ),
    );
    n.clone()
        < (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[17, 0, 0]).clone()) {
            k => {
                if (k <= BigInt::ZERO) {
                    BigInt::ZERO
                } else {
                    k
                }
            }
        })
        && (n.clone()
            < (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[216, 0]).clone())
            {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            })
            || (match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[223, 255])
                .clone())
            {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            }) < n.clone())
}

pub fn lx_escape(bytes: bool, quote: u8, cs: List<u8>) -> Option<(List<u8>, List<u8>)> {
    match (crate::Bytes::uncons(cs.clone())) {
        Option::<(u8, List<u8>)>::None => Option::<(List<u8>, List<u8>)>::None,
        Option::Some((y, ys)) => {
            if (member(identity::<List<u8>>(List::literal(b"'\"\\nrt0")), y)
                || quote == b'"' && y == b'\n')
            {
                Option::Some((
                    identity::<List<u8>>(List::cons(y, identity::<List<u8>>(List::nil()))),
                    ys.clone(),
                ))
            } else {
                if (quote == b'"'
                    && (y == b'\r'
                        && lx_starts(
                            Rc::new(move |a: u8| -> bool { b'\n' == a }) as Rc<dyn Fn(u8) -> bool>,
                            ys.clone(),
                        )))
                {
                    Option::Some((
                        identity::<List<u8>>(List::cons(
                            y,
                            identity::<List<u8>>(List::literal(b"\n")),
                        )),
                        tl(ys.clone()),
                    ))
                } else {
                    if (y == b'x') {
                        {
                            let ds = crate::runtime::Product_Type::fst_borrowed(&identity::<(
                                List<u8>,
                                List<u8>,
                            )>(
                                crate::Bytes::text_split(
                                    match (num_bigint::BigInt::from_bytes_be(
                                        num_bigint::Sign::Plus,
                                        &[2],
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
                                    ys.clone(),
                                ),
                            ));
                            if (crate::Bytes::text_length(ds.clone())
                                == (match (num_bigint::BigInt::from_bytes_be(
                                    num_bigint::Sign::Plus,
                                    &[2],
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
                                && (list_all(
                                    Rc::new(move |a: u8| -> bool { lx_hex(a) })
                                        as Rc<dyn Fn(u8) -> bool>,
                                    ds.clone(),
                                ) && (bytes
                                    || member(
                                        identity::<List<u8>>(List::literal(b"01234567")),
                                        hd(ds.clone()),
                                    ))))
                            {
                                Option::Some((
                                    identity::<List<u8>>(List::cons(y, ds.clone())),
                                    crate::runtime::Product_Type::snd_borrowed(&identity::<(
                                        List<u8>,
                                        List<u8>,
                                    )>(
                                        crate::Bytes::text_split(
                                            match (num_bigint::BigInt::from_bytes_be(
                                                num_bigint::Sign::Plus,
                                                &[2],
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
                                            ys.clone(),
                                        ),
                                    )),
                                ))
                            } else {
                                Option::<(List<u8>, List<u8>)>::None
                            }
                        }
                    } else {
                        if (!bytes
                            && (y == b'u'
                                && lx_starts(
                                    Rc::new(move |a: u8| -> bool { b'{' == a })
                                        as Rc<dyn Fn(u8) -> bool>,
                                    ys.clone(),
                                )))
                        {
                            match (identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
                                Rc::new(move |d: u8| -> bool { lx_hex(d) || d == b'_' })
                                    as Rc<dyn Fn(u8) -> bool>,
                                tl(ys.clone()),
                            ))) {
                                (ds, tail) => {
                                    if (lx_starts(
                                        Rc::new(move |a: u8| -> bool { lx_hex(a) })
                                            as Rc<dyn Fn(u8) -> bool>,
                                        ds.clone(),
                                    ) && (crate::Bytes::text_length(filter(
                                        Rc::new(move |a: u8| -> bool { lx_hex(a) })
                                            as Rc<dyn Fn(u8) -> bool>,
                                        ds.clone(),
                                    )) <= (match (num_bigint::BigInt::from_bytes_be(
                                        num_bigint::Sign::Plus,
                                        &[6],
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
                                    }) && (lx_scalar_escape(ds.clone())
                                        && lx_starts(
                                            Rc::new(move |a: u8| -> bool { b'}' == a })
                                                as Rc<dyn Fn(u8) -> bool>,
                                            tail.clone(),
                                        ))))
                                    {
                                        Option::Some((
                                            append(
                                                identity::<List<u8>>(List::literal(b"u{")),
                                                append(
                                                    ds.clone(),
                                                    identity::<List<u8>>(List::literal(b"}")),
                                                ),
                                            ),
                                            tl(tail.clone()),
                                        ))
                                    } else {
                                        Option::<(List<u8>, List<u8>)>::None
                                    }
                                }
                                _ => panic!("non-exhaustive match"),
                            }
                        } else {
                            Option::<(List<u8>, List<u8>)>::None
                        }
                    }
                }
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn lx_char_body(bytes: bool, s: List<u8>) -> bool {
    match (crate::Bytes::uncons(s.clone())) {
        Option::<(u8, List<u8>)>::None => false,
        Option::Some((y, ys)) => {
            if (y == b'\\') {
                match (lx_escape(bytes, b'\'', ys.clone())) {
                    Option::<(List<u8>, List<u8>)>::None => false,
                    Option::Some((_, xs)) => match (crate::Bytes::uncons(xs.clone())) {
                        Option::<(u8, List<u8>)>::None => true,
                        Option::Some((_, _)) => false,
                        _ => panic!("non-exhaustive match"),
                    },
                    _ => panic!("non-exhaustive match"),
                }
            } else {
                if (y & 128u8 != 0) {
                    !bytes
                        && (crate::Bytes::text_length(ys.clone())
                            <= (match (num_bigint::BigInt::from_bytes_be(
                                num_bigint::Sign::Plus,
                                &[3],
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
                            && list_all(
                                Rc::new(move |d: u8| -> bool { d & 128u8 != 0 && !(d & 64u8 != 0) })
                                    as Rc<dyn Fn(u8) -> bool>,
                                ys.clone(),
                            ))
                } else {
                    crate::Bytes::text_equal(ys.clone(), identity::<List<u8>>(List::nil()))
                        && !member(identity::<List<u8>>(List::literal(b"\n\r\t'")), y)
                }
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn lx_prepend(prefix: List<u8>, chunk: (List<u8>, List<u8>)) -> (List<u8>, List<u8>) {
    (
        append(
            prefix.clone(),
            crate::runtime::Product_Type::fst_borrowed(&chunk.clone()),
        ),
        crate::runtime::Product_Type::snd_borrowed(&chunk.clone()),
    )
}

pub fn lx_quoted(x1ca: bool, x2ca: u8, xa: List<u8>) -> Option<(List<u8>, List<u8>)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(u8, List<u8>)>::None => Option::<(List<u8>, List<u8>)>::None,
        Option::Some((y, ys)) => {
            if (y == x2ca) {
                Option::Some((
                    identity::<List<u8>>(List::cons(y, identity::<List<u8>>(List::nil()))),
                    ys.clone(),
                ))
            } else {
                if (y == b'\\') {
                    match (crate::Bytes::uncons(ys.clone())) {
                        Option::<(u8, List<u8>)>::None => Option::<(List<u8>, List<u8>)>::None,
                        Option::Some((ya, ysa)) => {
                            if (crate::runtime::Option::is_none_borrowed(&lx_escape(
                                x1ca,
                                x2ca,
                                ys.clone(),
                            ))) {
                                Option::<(List<u8>, List<u8>)>::None
                            } else {
                                crate::runtime::Option::map_option_borrowed(
                                    ({
                                        Rc::new(
                                            move |a: (List<u8>, List<u8>)| -> (List<u8>, List<u8>) {
                                                lx_prepend(
                                                    identity::<List<u8>>(List::cons(
                                                        y,
                                                        identity::<List<u8>>(List::cons(
                                                            ya,
                                                            identity::<List<u8>>(List::nil()),
                                                        )),
                                                    )),
                                                    a.clone(),
                                                )
                                            },
                                        )
                                    })
                                        as Rc<dyn Fn((List<u8>, List<u8>)) -> (List<u8>, List<u8>)>,
                                    &lx_quoted(x1ca, x2ca, ysa.clone()),
                                )
                            }
                        }
                        _ => panic!("non-exhaustive match"),
                    }
                } else {
                    if (x1ca && y & 128u8 != 0) {
                        Option::<(List<u8>, List<u8>)>::None
                    } else {
                        crate::runtime::Option::map_option_borrowed(
                            ({
                                Rc::new(move |a: (List<u8>, List<u8>)| -> (List<u8>, List<u8>) {
                                    lx_prepend(
                                        identity::<List<u8>>(List::cons(
                                            y,
                                            identity::<List<u8>>(List::nil()),
                                        )),
                                        a.clone(),
                                    )
                                })
                            })
                                as Rc<dyn Fn((List<u8>, List<u8>)) -> (List<u8>, List<u8>)>,
                            &lx_quoted(x1ca, x2ca, ys.clone()),
                        )
                    }
                }
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn lx_char_literal(bytes: bool, cs: List<u8>) -> Option<(List<u8>, List<u8>)> {
    match (lx_quoted(bytes, b'\'', cs.clone())) {
        Option::<(List<u8>, List<u8>)>::None => Option::<(List<u8>, List<u8>)>::None,
        Option::Some((body, rest)) => {
            if (lx_char_body(bytes, butlast(body.clone()))) {
                lx_no_suffix((
                    identity::<List<u8>>(List::cons(b'\'', body.clone())),
                    rest.clone(),
                ))
            } else {
                Option::<(List<u8>, List<u8>)>::None
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn lx_name_char(c: u8) -> bool {
    lx_name_start(c) || lx_digit(c)
}

pub fn lx_apo(cs: List<u8>) -> Option<(LexKind, (List<u8>, List<u8>))> {
    if (lx_starts(
        Rc::new(move |a: u8| -> bool { lx_name_start(a) }) as Rc<dyn Fn(u8) -> bool>,
        cs.clone(),
    )) {
        match (identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
            Rc::new(move |a: u8| -> bool { lx_name_char(a) }) as Rc<dyn Fn(u8) -> bool>,
            cs.clone(),
        ))) {
            (w, rest) => {
                if (lx_starts(
                    Rc::new(move |a: u8| -> bool { b'\'' == a }) as Rc<dyn Fn(u8) -> bool>,
                    rest.clone(),
                )) {
                    if (lx_char_body(false, w.clone())) {
                        crate::runtime::Option::map_option_borrowed(
                            Rc::new(
                                move |a: (List<u8>, List<u8>)| -> (LexKind, (List<u8>, List<u8>)) {
                                    (LexKind::LiteralTok, a.clone())
                                },
                            )
                                as Rc<
                                    dyn Fn((List<u8>, List<u8>)) -> (LexKind, (List<u8>, List<u8>)),
                                >,
                            &lx_no_suffix((
                                identity::<List<u8>>(List::cons(
                                    b'\'',
                                    append(w.clone(), identity::<List<u8>>(List::literal(b"'"))),
                                )),
                                tl(rest.clone()),
                            )),
                        )
                    } else {
                        Option::<(LexKind, (List<u8>, List<u8>))>::None
                    }
                } else {
                    if (crate::Bytes::text_equal(
                        w.clone(),
                        identity::<List<u8>>(List::literal(b"r")),
                    ) && (lx_starts(
                        Rc::new(move |a: u8| -> bool { b'#' == a }) as Rc<dyn Fn(u8) -> bool>,
                        rest.clone(),
                    ) && lx_starts(
                        Rc::new(move |a: u8| -> bool { lx_name_start(a) })
                            as Rc<dyn Fn(u8) -> bool>,
                        tl(rest.clone()),
                    ))) {
                        Option::Some((
                            LexKind::NameTok,
                            lx_prepend(
                                identity::<List<u8>>(List::literal(b"'r#")),
                                identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
                                    Rc::new(move |a: u8| -> bool { lx_name_char(a) })
                                        as Rc<dyn Fn(u8) -> bool>,
                                    tl(rest.clone()),
                                )),
                            ),
                        ))
                    } else {
                        Option::Some((
                            LexKind::NameTok,
                            (
                                identity::<List<u8>>(List::cons(b'\'', w.clone())),
                                rest.clone(),
                            ),
                        ))
                    }
                }
            }
            _ => panic!("non-exhaustive match"),
        }
    } else {
        crate::runtime::Option::map_option_borrowed(
            Rc::new(
                move |a: (List<u8>, List<u8>)| -> (LexKind, (List<u8>, List<u8>)) {
                    (LexKind::LiteralTok, a.clone())
                },
            ) as Rc<dyn Fn((List<u8>, List<u8>)) -> (LexKind, (List<u8>, List<u8>))>,
            &lx_char_literal(false, cs.clone()),
        )
    }
}

pub fn lx_block_comment(x1ca: BigInt, xa: List<u8>) -> Option<(List<u8>, List<u8>)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(u8, List<u8>)>::None => Option::<(List<u8>, List<u8>)>::None,
        Option::Some((y, ys)) => match (crate::Bytes::uncons(ys.clone())) {
            Option::<(u8, List<u8>)>::None => Option::<(List<u8>, List<u8>)>::None,
            Option::Some((ya, ysa)) => {
                if (y == b'*' && ya == b'/') {
                    if (x1ca.clone() == BigInt::ZERO) {
                        Option::Some((
                            identity::<List<u8>>(List::cons(
                                y,
                                identity::<List<u8>>(List::cons(
                                    ya,
                                    identity::<List<u8>>(List::nil()),
                                )),
                            )),
                            ysa.clone(),
                        ))
                    } else {
                        crate::runtime::Option::map_option_borrowed(
                            ({
                                Rc::new(move |a: (List<u8>, List<u8>)| -> (List<u8>, List<u8>) {
                                    lx_prepend(
                                        identity::<List<u8>>(List::cons(
                                            y,
                                            identity::<List<u8>>(List::cons(
                                                ya,
                                                identity::<List<u8>>(List::nil()),
                                            )),
                                        )),
                                        a.clone(),
                                    )
                                })
                            })
                                as Rc<dyn Fn((List<u8>, List<u8>)) -> (List<u8>, List<u8>)>,
                            &lx_block_comment(
                                match ((x1ca, <BigInt as One>::one().clone())) {
                                    (m, n) => {
                                        if (m <= n) {
                                            BigInt::ZERO
                                        } else {
                                            m - n
                                        }
                                    }
                                },
                                ysa.clone(),
                            ),
                        )
                    }
                } else {
                    if (y == b'/' && ya == b'*') {
                        crate::runtime::Option::map_option_borrowed(
                            ({
                                Rc::new(move |a: (List<u8>, List<u8>)| -> (List<u8>, List<u8>) {
                                    lx_prepend(
                                        identity::<List<u8>>(List::cons(
                                            y,
                                            identity::<List<u8>>(List::cons(
                                                ya,
                                                identity::<List<u8>>(List::nil()),
                                            )),
                                        )),
                                        a.clone(),
                                    )
                                })
                            })
                                as Rc<dyn Fn((List<u8>, List<u8>)) -> (List<u8>, List<u8>)>,
                            &lx_block_comment(suc(x1ca), ysa.clone()),
                        )
                    } else {
                        crate::runtime::Option::map_option_borrowed(
                            ({
                                Rc::new(move |a: (List<u8>, List<u8>)| -> (List<u8>, List<u8>) {
                                    lx_prepend(
                                        identity::<List<u8>>(List::cons(
                                            y,
                                            identity::<List<u8>>(List::nil()),
                                        )),
                                        a.clone(),
                                    )
                                })
                            })
                                as Rc<dyn Fn((List<u8>, List<u8>)) -> (List<u8>, List<u8>)>,
                            &lx_block_comment(
                                x1ca,
                                identity::<List<u8>>(List::cons(ya, ysa.clone())),
                            ),
                        )
                    }
                }
            }
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn lx_punctuation(cs: List<u8>) -> Option<(List<u8>, List<u8>)> {
    let triple = crate::runtime::Product_Type::fst_borrowed(&identity::<(List<u8>, List<u8>)>(
        crate::Bytes::text_split(
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[3]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
            cs.clone(),
        ),
    ));
    let pair = crate::runtime::Product_Type::fst_borrowed(&identity::<(List<u8>, List<u8>)>(
        crate::Bytes::text_split(
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
            cs.clone(),
        ),
    ));
    if (member(
        identity::<List<List<u8>>>(List::cons(
            identity::<List<u8>>(List::literal(b">>=")),
            identity::<List<List<u8>>>(List::cons(
                identity::<List<u8>>(List::literal(b"<<=")),
                identity::<List<List<u8>>>(List::cons(
                    identity::<List<u8>>(List::literal(b"..=")),
                    identity::<List<List<u8>>>(List::cons(
                        identity::<List<u8>>(List::literal(b"...")),
                        identity::<List<List<u8>>>(List::nil()),
                    )),
                )),
            )),
        )),
        triple.clone(),
    )) {
        Option::Some((
            triple.clone(),
            crate::runtime::Product_Type::snd_borrowed(&identity::<(List<u8>, List<u8>)>(
                crate::Bytes::text_split(
                    match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[3]).clone())
                    {
                        k => {
                            if (k <= BigInt::ZERO) {
                                BigInt::ZERO
                            } else {
                                k
                            }
                        }
                    },
                    cs.clone(),
                ),
            )),
        ))
    } else {
        if (member(identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"::")),
            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"->")),
                identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"=>")),
                    identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"==")),
                        identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"!=")),
                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"<=")),
                                identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b">=")),
                                    identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"&&")),
                                        identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"||")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"<<")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b">>")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"+=")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"-=")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"*=")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"/=")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"%=")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"&=")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"|=")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"^=")),
                                            identity::<List<List<u8>>>(List::cons(identity::<List<u8>>(List::literal(b"..")),
                                            identity::<List<List<u8>>>(List::nil()))))))))))))))))))))))))))))))))))))))))),
        pair.clone())) {
      Option::Some((pair.clone(), crate::runtime::Product_Type::snd_borrowed(&identity::<(List<u8>,
              List<u8>)>(crate::Bytes::text_split(match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,
                    &[2]).clone()) {
                  k => if (k <= BigInt::ZERO) {
                    BigInt::ZERO
                  } else {
                    k
                  }
                }, cs.clone())))))
    } else {
      if (lx_starts(Rc::new(move |a: u8| -> bool {
              member(identity::<List<u8>>(List::literal(b"()[]{};,:.@#!$?=<>+-*/%&|^~")),
                a)
            }) as Rc<dyn Fn(u8) -> bool>, cs.clone())) {
        Option::Some((crate::runtime::Product_Type::fst_borrowed(&identity::<(List<u8>,
                List<u8>)>(crate::Bytes::text_split(<BigInt as One>::one(),
                  cs.clone()))), crate::runtime::Product_Type::snd_borrowed(&identity::<(List<u8>,
                List<u8>)>(crate::Bytes::text_split(<BigInt as One>::one(),
                  cs.clone())))))
      } else {
        Option::<(List<u8>, List<u8>)>::None
      }
    }
    }
}

pub fn lx_number_suffix(
    floating: bool,
    part: (List<u8>, List<u8>),
) -> Option<(List<u8>, List<u8>)> {
    {
        let (word, rest) = part.clone();
        match (identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
            Rc::new(move |a: u8| -> bool { lx_name_char(a) }) as Rc<dyn Fn(u8) -> bool>,
            rest.clone(),
        ))) {
            (suffix, tail) => {
                if (member(
                    identity::<List<List<u8>>>(List::cons(
                        identity::<List<u8>>(List::nil()),
                        identity::<List<List<u8>>>(List::cons(
                            identity::<List<u8>>(List::literal(b"f32")),
                            identity::<List<List<u8>>>(List::cons(
                                identity::<List<u8>>(List::literal(b"f64")),
                                identity::<List<List<u8>>>(List::nil()),
                            )),
                        )),
                    )),
                    suffix.clone(),
                ) || !floating
                    && member(
                        identity::<List<List<u8>>>(List::cons(
                            identity::<List<u8>>(List::literal(b"u8")),
                            identity::<List<List<u8>>>(List::cons(
                                identity::<List<u8>>(List::literal(b"u16")),
                                identity::<List<List<u8>>>(List::cons(
                                    identity::<List<u8>>(List::literal(b"u32")),
                                    identity::<List<List<u8>>>(List::cons(
                                        identity::<List<u8>>(List::literal(b"u64")),
                                        identity::<List<List<u8>>>(List::cons(
                                            identity::<List<u8>>(List::literal(b"u128")),
                                            identity::<List<List<u8>>>(List::cons(
                                                identity::<List<u8>>(List::literal(b"usize")),
                                                identity::<List<List<u8>>>(List::cons(
                                                    identity::<List<u8>>(List::literal(b"i8")),
                                                    identity::<List<List<u8>>>(List::cons(
                                                        identity::<List<u8>>(List::literal(b"i16")),
                                                        identity::<List<List<u8>>>(List::cons(
                                                            identity::<List<u8>>(List::literal(
                                                                b"i32",
                                                            )),
                                                            identity::<List<List<u8>>>(List::cons(
                                                                identity::<List<u8>>(
                                                                    List::literal(b"i64"),
                                                                ),
                                                                identity::<List<List<u8>>>(
                                                                    List::cons(
                                                                        identity::<List<u8>>(
                                                                            List::literal(b"i128"),
                                                                        ),
                                                                        identity::<List<List<u8>>>(
                                                                            List::cons(
                                                                                identity::<List<u8>>(
                                                                                    List::literal(
                                                                                        b"isize",
                                                                                    ),
                                                                                ),
                                                                                identity::<
                                                                                    List<List<u8>>,
                                                                                >(
                                                                                    List::nil()
                                                                                ),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                ),
                                                            )),
                                                        )),
                                                    )),
                                                )),
                                            )),
                                        )),
                                    )),
                                )),
                            )),
                        )),
                        suffix.clone(),
                    ))
                {
                    Option::Some((append(word.clone(), suffix.clone()), tail.clone()))
                } else {
                    Option::<(List<u8>, List<u8>)>::None
                }
            }
            _ => panic!("non-exhaustive match"),
        }
    }
}

pub fn lx_num_char(c: u8) -> bool {
    lx_digit(c) || c == b'_'
}

pub fn lx_decimal(cs: List<u8>) -> Option<(List<u8>, List<u8>)> {
    lx_number_suffix(
        false,
        identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
            Rc::new(move |a: u8| -> bool { lx_num_char(a) }) as Rc<dyn Fn(u8) -> bool>,
            cs.clone(),
        )),
    )
}

pub fn lx_numeric(cs: List<u8>) -> Option<(List<u8>, List<u8>)> {
    let tag = crate::runtime::Product_Type::fst_borrowed(&identity::<(List<u8>, List<u8>)>(
        crate::Bytes::text_split(
            match (num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[2]).clone()) {
                k => {
                    if (k <= BigInt::ZERO) {
                        BigInt::ZERO
                    } else {
                        k
                    }
                }
            },
            cs.clone(),
        ),
    ));
    if (member(
        identity::<List<List<u8>>>(List::cons(
            identity::<List<u8>>(List::literal(b"0b")),
            identity::<List<List<u8>>>(List::cons(
                identity::<List<u8>>(List::literal(b"0o")),
                identity::<List<List<u8>>>(List::cons(
                    identity::<List<u8>>(List::literal(b"0x")),
                    identity::<List<List<u8>>>(List::nil()),
                )),
            )),
        )),
        tag.clone(),
    )) {
        match (if (crate::Bytes::text_equal(
            tag.clone(),
            identity::<List<u8>>(List::literal(b"0b")),
        )) {
            identity::<List<u8>>(List::literal(b"01"))
        } else {
            if (crate::Bytes::text_equal(tag.clone(), identity::<List<u8>>(List::literal(b"0o")))) {
                identity::<List<u8>>(List::literal(b"01234567"))
            } else {
                identity::<List<u8>>(List::literal(b"0123456789abcdefABCDEF"))
            }
        }) {
            allowed => match (identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
                ({
                    let allowed_cap = allowed.clone();
                    Rc::new(move |d: u8| -> bool { d == b'_' || member(allowed_cap.clone(), d) })
                }) as Rc<dyn Fn(u8) -> bool>,
                crate::runtime::Product_Type::snd_borrowed(&identity::<(List<u8>, List<u8>)>(
                    crate::Bytes::text_split(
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
                        cs.clone(),
                    ),
                )),
            ))) {
                (ds, rest) => {
                    if (list_ex(
                        ({
                            let allowed_cap = allowed.clone();
                            Rc::new(move |a: u8| -> bool { member(allowed_cap.clone(), a) })
                        }) as Rc<dyn Fn(u8) -> bool>,
                        ds.clone(),
                    ) && !lx_starts(
                        Rc::new(move |a: u8| -> bool { lx_digit(a) }) as Rc<dyn Fn(u8) -> bool>,
                        rest.clone(),
                    )) {
                        lx_number_suffix(false, (append(tag.clone(), ds.clone()), rest.clone()))
                    } else {
                        Option::<(List<u8>, List<u8>)>::None
                    }
                }
                _ => panic!("non-exhaustive match"),
            },
            _ => panic!("non-exhaustive match"),
        }
    } else {
        lx_decimal(cs.clone())
    }
}

pub fn lx_strip<A>(x1a: List<A>, x2a: List<A>) -> Option<List<A>>
where
    A: Clone + Equal + 'static,
{
    match (crate::Bytes::uncons(x1a.clone())) {
        Option::<(A, List<A>)>::None => Option::Some(x2a.clone()),
        Option::Some((y, ys)) => match (crate::Bytes::uncons(x2a.clone())) {
            Option::<(A, List<A>)>::None => Option::<List<A>>::None,
            Option::Some((ya, ysa)) => {
                if (eq(y.clone(), ya.clone())) {
                    lx_strip(ys.clone(), ysa.clone())
                } else {
                    Option::<List<A>>::None
                }
            }
            _ => panic!("non-exhaustive match"),
        },
        _ => panic!("non-exhaustive match"),
    }
}

pub fn lx_raw_body(x1ba: List<u8>, xa: List<u8>) -> Option<(List<u8>, List<u8>)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::<(u8, List<u8>)>::None => Option::<(List<u8>, List<u8>)>::None,
        Option::Some((y, ys)) => {
            if (y == b'"') {
                match (lx_strip(x1ba.clone(), ys.clone())) {
                    Option::<List<u8>>::None => crate::runtime::Option::map_option_borrowed(
                        ({
                            Rc::new(move |a: (List<u8>, List<u8>)| -> (List<u8>, List<u8>) {
                                lx_prepend(
                                    identity::<List<u8>>(List::cons(
                                        y,
                                        identity::<List<u8>>(List::nil()),
                                    )),
                                    a.clone(),
                                )
                            })
                        })
                            as Rc<dyn Fn((List<u8>, List<u8>)) -> (List<u8>, List<u8>)>,
                        &lx_raw_body(x1ba.clone(), ys.clone()),
                    ),
                    Option::Some(rest) => Option::Some((
                        identity::<List<u8>>(List::cons(y, x1ba.clone())),
                        rest.clone(),
                    )),
                    _ => panic!("non-exhaustive match"),
                }
            } else {
                crate::runtime::Option::map_option_borrowed(
                    ({
                        Rc::new(move |a: (List<u8>, List<u8>)| -> (List<u8>, List<u8>) {
                            lx_prepend(
                                identity::<List<u8>>(List::cons(
                                    y,
                                    identity::<List<u8>>(List::nil()),
                                )),
                                a.clone(),
                            )
                        })
                    })
                        as Rc<dyn Fn((List<u8>, List<u8>)) -> (List<u8>, List<u8>)>,
                    &lx_raw_body(x1ba.clone(), ys.clone()),
                )
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn lx_word(cs: List<u8>) -> Option<(LexKind, (List<u8>, List<u8>))> {
    match (identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
        Rc::new(move |a: u8| -> bool { lx_name_char(a) }) as Rc<dyn Fn(u8) -> bool>,
        cs.clone(),
    ))) {
        (w, rest) => {
            if (member(
                identity::<List<List<u8>>>(List::cons(
                    identity::<List<u8>>(List::literal(b"r")),
                    identity::<List<List<u8>>>(List::cons(
                        identity::<List<u8>>(List::literal(b"br")),
                        identity::<List<List<u8>>>(List::cons(
                            identity::<List<u8>>(List::literal(b"cr")),
                            identity::<List<List<u8>>>(List::nil()),
                        )),
                    )),
                )),
                w.clone(),
            )) {
                match (identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
                    Rc::new(move |a: u8| -> bool { b'#' == a }) as Rc<dyn Fn(u8) -> bool>,
                    rest.clone(),
                ))) {
                    (hs, tail) => {
                        if (lx_starts(
                            Rc::new(move |a: u8| -> bool { b'"' == a }) as Rc<dyn Fn(u8) -> bool>,
                            tail.clone(),
                        )) {
                            if ((match (num_bigint::BigInt::from_bytes_be(
                                num_bigint::Sign::Plus,
                                &[255],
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
                            }) < crate::Bytes::text_length(hs.clone()))
                            {
                                Option::<(LexKind, (List<u8>, List<u8>))>::None
                            } else {
                                bind(
                                    lx_raw_body(hs.clone(), tl(tail.clone())),
                                    ({
                                        let hs_cap = hs.clone();
                                        let w_cap = w.clone();
                                        Rc::new(move |chunk: (List<u8>, List<u8>)| -> Option<(LexKind,
                      (List<u8>, List<u8>))> {
                      if (crate::Bytes::text_equal(w_cap.clone(), identity::<List<u8>>(List::literal(b"br"))) && list_ex(
                          Rc::new(move |a: u8| -> bool {
                              a & 128u8 != 0
                            }) as Rc<dyn Fn(u8) -> bool>, crate::runtime::Product_Type::fst_borrowed(&chunk.clone()))) {
                        Option::<(LexKind, (List<u8>, List<u8>))>::None
                      } else {
                        crate::runtime::Option::map_option_borrowed(Rc::new(move |a: (List<u8>,
                              List<u8>)| -> (LexKind, (List<u8>, List<u8>)) {
                              (LexKind::LiteralTok, a.clone())
                            }) as Rc<dyn Fn((List<u8>, List<u8>)) -> (LexKind, (List<u8>,
                              List<u8>))>, &lx_no_suffix(lx_prepend(append(w_cap.clone(),
                                append(hs_cap.clone(), identity::<List<u8>>(List::literal(b"\"")))),
                              chunk.clone())))
                      }
                    })
                                    })
                                        as Rc<
                                            dyn Fn(
                                                (List<u8>, List<u8>),
                                            )
                                                -> Option<(LexKind, (List<u8>, List<u8>))>,
                                        >,
                                )
                            }
                        } else {
                            if (crate::Bytes::text_equal(
                                w.clone(),
                                identity::<List<u8>>(List::literal(b"r")),
                            ) && (crate::Bytes::text_equal(
                                hs.clone(),
                                identity::<List<u8>>(List::literal(b"#")),
                            ) && lx_starts(
                                Rc::new(move |a: u8| -> bool { lx_name_start(a) })
                                    as Rc<dyn Fn(u8) -> bool>,
                                tail.clone(),
                            ))) {
                                Option::Some((
                                    LexKind::NameTok,
                                    lx_prepend(
                                        identity::<List<u8>>(List::literal(b"r#")),
                                        identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
                                            Rc::new(move |a: u8| -> bool { lx_name_char(a) })
                                                as Rc<dyn Fn(u8) -> bool>,
                                            tail.clone(),
                                        )),
                                    ),
                                ))
                            } else {
                                Option::Some((LexKind::NameTok, (w.clone(), rest.clone())))
                            }
                        }
                    }
                    _ => panic!("non-exhaustive match"),
                }
            } else {
                if (member(
                    identity::<List<List<u8>>>(List::cons(
                        identity::<List<u8>>(List::literal(b"b")),
                        identity::<List<List<u8>>>(List::cons(
                            identity::<List<u8>>(List::literal(b"c")),
                            identity::<List<List<u8>>>(List::nil()),
                        )),
                    )),
                    w.clone(),
                ) && lx_starts(
                    Rc::new(move |a: u8| -> bool { b'"' == a }) as Rc<dyn Fn(u8) -> bool>,
                    rest.clone(),
                )) {
                    bind(
                        lx_quoted(
                            crate::Bytes::text_equal(
                                w.clone(),
                                identity::<List<u8>>(List::literal(b"b")),
                            ),
                            b'"',
                            tl(rest.clone()),
                        ),
                        ({
                            let w_cap = w.clone();
                            Rc::new(move |chunk: (List<u8>, List<u8>)| -> Option<(LexKind,
                  (List<u8>, List<u8>))> {
                  crate::runtime::Option::map_option_borrowed(Rc::new(move |a: (List<u8>,
                        List<u8>)| -> (LexKind, (List<u8>, List<u8>)) {
                        (LexKind::LiteralTok, a.clone())
                      }) as Rc<dyn Fn((List<u8>, List<u8>)) -> (LexKind, (List<u8>,
                        List<u8>))>, &lx_no_suffix(lx_prepend(append(w_cap.clone(),
                          identity::<List<u8>>(List::literal(b"\""))), chunk.clone())))
                })
                        })
                            as Rc<
                                dyn Fn(
                                    (List<u8>, List<u8>),
                                )
                                    -> Option<(LexKind, (List<u8>, List<u8>))>,
                            >,
                    )
                } else {
                    if (crate::Bytes::text_equal(
                        w.clone(),
                        identity::<List<u8>>(List::literal(b"b")),
                    ) && lx_starts(
                        Rc::new(move |a: u8| -> bool { b'\'' == a }) as Rc<dyn Fn(u8) -> bool>,
                        rest.clone(),
                    )) {
                        crate::runtime::Option::map_option_borrowed(
                            ({
                                let w_cap = w.clone();
                                Rc::new(move |chunk: (List<u8>, List<u8>)| -> (LexKind,
                    (List<u8>, List<u8>)) {
                    (LexKind::LiteralTok, lx_prepend(w_cap.clone(), chunk.clone()))
                  })
                            })
                                as Rc<
                                    dyn Fn((List<u8>, List<u8>)) -> (LexKind, (List<u8>, List<u8>)),
                                >,
                            &lx_char_literal(true, tl(rest.clone())),
                        )
                    } else {
                        Option::Some((LexKind::NameTok, (w.clone(), rest.clone())))
                    }
                }
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn lx_next(input: List<u8>) -> Option<(LexKind, (List<u8>, List<u8>))> {
    match (crate::Bytes::uncons(input.clone())) {
        Option::<(u8, List<u8>)>::None => Option::<(LexKind, (List<u8>, List<u8>))>::None,
        Option::Some((y, ys)) => {
            if (lx_name_start(y)) {
                lx_word(input.clone())
            } else {
                if (lx_digit(y)) {
                    crate::runtime::Option::map_option_borrowed(
                        Rc::new(
                            move |a: (List<u8>, List<u8>)| -> (LexKind, (List<u8>, List<u8>)) {
                                (LexKind::LiteralTok, a.clone())
                            },
                        )
                            as Rc<dyn Fn((List<u8>, List<u8>)) -> (LexKind, (List<u8>, List<u8>))>,
                        &lx_numeric(input.clone()),
                    )
                } else {
                    if (y == b'"') {
                        bind(
                            lx_quoted(false, y, ys.clone()),
                            ({
                                Rc::new(move |chunk: (List<u8>, List<u8>)| -> Option<(LexKind,
                    (List<u8>, List<u8>))> {
                    crate::runtime::Option::map_option_borrowed(Rc::new(move |a: (List<u8>,
                          List<u8>)| -> (LexKind, (List<u8>, List<u8>)) {
                          (LexKind::LiteralTok, a.clone())
                        }) as Rc<dyn Fn((List<u8>, List<u8>)) -> (LexKind, (List<u8>,
                          List<u8>))>, &lx_no_suffix(lx_prepend(identity::<List<u8>>(List::cons(y,
                              identity::<List<u8>>(List::nil()))), chunk.clone())))
                  })
                            })
                                as Rc<
                                    dyn Fn(
                                        (List<u8>, List<u8>),
                                    )
                                        -> Option<(LexKind, (List<u8>, List<u8>))>,
                                >,
                        )
                    } else {
                        if (y == b'\'') {
                            lx_apo(ys.clone())
                        } else {
                            if (y == b'/'
                                && lx_starts(
                                    ({ Rc::new(move |a: u8| -> bool { y == a }) })
                                        as Rc<dyn Fn(u8) -> bool>,
                                    ys.clone(),
                                ))
                            {
                                Option::Some((
                                    LexKind::CommentTok,
                                    lx_prepend(
                                        identity::<List<u8>>(List::literal(b"//")),
                                        identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
                                            Rc::new(move |d: u8| -> bool { d != b'\n' })
                                                as Rc<dyn Fn(u8) -> bool>,
                                            tl(ys.clone()),
                                        )),
                                    ),
                                ))
                            } else {
                                if (y == b'/'
                                    && lx_starts(
                                        Rc::new(move |a: u8| -> bool { b'*' == a })
                                            as Rc<dyn Fn(u8) -> bool>,
                                        ys.clone(),
                                    ))
                                {
                                    crate::runtime::Option::map_option_borrowed(Rc::new(move |chunk: (List<u8>,
                      List<u8>)| -> (LexKind, (List<u8>, List<u8>)) {
                      (LexKind::CommentTok, lx_prepend(identity::<List<u8>>(List::literal(b"/*")),
                          chunk.clone()))
                    }) as Rc<dyn Fn((List<u8>, List<u8>)) -> (LexKind, (List<u8>,
                      List<u8>))>, &lx_block_comment(BigInt::ZERO, tl(ys.clone())))
                                } else {
                                    crate::runtime::Option::map_option_borrowed(Rc::new(move |a: (List<u8>,
                      List<u8>)| -> (LexKind, (List<u8>, List<u8>)) {
                      (LexKind::PunctTok, a.clone())
                    }) as Rc<dyn Fn((List<u8>, List<u8>)) -> (LexKind, (List<u8>,
                      List<u8>))>, &lx_punctuation(input.clone()))
                                }
                            }
                        }
                    }
                }
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn lx_space(c: u8) -> bool {
    member(identity::<List<u8>>(List::literal(b" \t\n\x0b\x0c\r")), c)
}

pub fn lx_delim(s: List<u8>) -> Option<Delim> {
    if (crate::Bytes::text_equal(s.clone(), identity::<List<u8>>(List::literal(b"(")))) {
        Option::Some(Delim::Round)
    } else {
        if (crate::Bytes::text_equal(s.clone(), identity::<List<u8>>(List::literal(b"[")))) {
            Option::Some(Delim::Square)
        } else {
            if (crate::Bytes::text_equal(s.clone(), identity::<List<u8>>(List::literal(b"{")))) {
                Option::Some(Delim::Curly)
            } else {
                Option::<Delim>::None
            }
        }
    }
}

pub fn lx_close(x0: Delim) -> List<u8> {
    crate::parser::lx_close_borrowed(&x0)
}

pub(crate) fn lx_close_borrowed(x0: &Delim) -> List<u8> {
    match (x0) {
        Delim::Round => identity::<List<u8>>(List::literal(b")")),
        Delim::Square => identity::<List<u8>>(List::literal(b"]")),
        Delim::Curly => identity::<List<u8>>(List::literal(b"}")),
    }
}

pub fn lx_scan(
    fuel: BigInt,
    cs: List<u8>,
    acc: List<Lexeme>,
    stk: List<(Delim, List<Lexeme>)>,
) -> Option<List<Lexeme>> {
    match (crate::Bytes::uncons(cs.clone())) {
        Option::<(u8, List<u8>)>::None => {
            if (null(stk.clone())) {
                Option::Some(rev(acc.clone()))
            } else {
                Option::<List<Lexeme>>::None
            }
        }
        Option::Some((y, ys)) => {
            if (fuel.clone() == BigInt::ZERO) {
                Option::<List<Lexeme>>::None
            } else {
                if (lx_space(y)) {
                    lx_scan(
                        match ((fuel, <BigInt as One>::one().clone())) {
                            (m, n) => {
                                if (m <= n) {
                                    BigInt::ZERO
                                } else {
                                    m - n
                                }
                            }
                        },
                        crate::runtime::Product_Type::snd_borrowed(
                            &identity::<(List<u8>, List<u8>)>(crate::Bytes::byte_span(
                                Rc::new(move |a: u8| -> bool { lx_space(a) })
                                    as Rc<dyn Fn(u8) -> bool>,
                                ys.clone(),
                            )),
                        ),
                        acc.clone(),
                        stk.clone(),
                    )
                } else {
                    match (lx_next(cs.clone())) {
                        Option::<(LexKind, (List<u8>, List<u8>))>::None => {
                            Option::<List<Lexeme>>::None
                        }
                        Option::Some((LexKind::NameTok, (s, tail))) => lx_scan(
                            match ((fuel, <BigInt as One>::one().clone())) {
                                (m, n) => {
                                    if (m <= n) {
                                        BigInt::ZERO
                                    } else {
                                        m - n
                                    }
                                }
                            },
                            tail.clone(),
                            identity::<List<Lexeme>>(List::cons(
                                Lexeme::Atom(
                                    LexKind::NameTok,
                                    identity::<List<u8>>(crate::Bytes::spelling_view(
                                        cs.clone(),
                                        s.clone(),
                                    )),
                                ),
                                acc.clone(),
                            )),
                            stk.clone(),
                        ),
                        Option::Some((LexKind::LiteralTok, (s, tail))) => lx_scan(
                            match ((fuel, <BigInt as One>::one().clone())) {
                                (m, n) => {
                                    if (m <= n) {
                                        BigInt::ZERO
                                    } else {
                                        m - n
                                    }
                                }
                            },
                            tail.clone(),
                            identity::<List<Lexeme>>(List::cons(
                                Lexeme::Atom(
                                    LexKind::LiteralTok,
                                    identity::<List<u8>>(crate::Bytes::spelling_view(
                                        cs.clone(),
                                        s.clone(),
                                    )),
                                ),
                                acc.clone(),
                            )),
                            stk.clone(),
                        ),
                        Option::Some((LexKind::PunctTok, (s, tail))) => match (lx_delim(s.clone()))
                        {
                            Option::<Delim>::None => {
                                if (member(
                                    identity::<List<List<u8>>>(List::cons(
                                        identity::<List<u8>>(List::literal(b")")),
                                        identity::<List<List<u8>>>(List::cons(
                                            identity::<List<u8>>(List::literal(b"]")),
                                            identity::<List<List<u8>>>(List::cons(
                                                identity::<List<u8>>(List::literal(b"}")),
                                                identity::<List<List<u8>>>(List::nil()),
                                            )),
                                        )),
                                    )),
                                    s.clone(),
                                )) {
                                    match (crate::Bytes::uncons(stk.clone())) {
                                        Option::<(
                                            (Delim, List<Lexeme>),
                                            List<(Delim, List<Lexeme>)>,
                                        )>::None => Option::<List<Lexeme>>::None,
                                        Option::Some(((d, outer), ysa)) => {
                                            if (crate::Bytes::text_equal(
                                                s.clone(),
                                                crate::parser::lx_close_borrowed(&d),
                                            )) {
                                                lx_scan(
                                                    match ((fuel, <BigInt as One>::one().clone())) {
                                                        (m, n) => {
                                                            if (m <= n) {
                                                                BigInt::ZERO
                                                            } else {
                                                                m - n
                                                            }
                                                        }
                                                    },
                                                    tail.clone(),
                                                    identity::<List<Lexeme>>(List::cons(
                                                        Lexeme::Group(
                                                            d,
                                                            Box::new(rev(acc.clone())),
                                                        ),
                                                        outer.clone(),
                                                    )),
                                                    ysa.clone(),
                                                )
                                            } else {
                                                Option::<List<Lexeme>>::None
                                            }
                                        }
                                        _ => panic!("non-exhaustive match"),
                                    }
                                } else {
                                    lx_scan(
                                        match ((fuel, <BigInt as One>::one().clone())) {
                                            (m, n) => {
                                                if (m <= n) {
                                                    BigInt::ZERO
                                                } else {
                                                    m - n
                                                }
                                            }
                                        },
                                        tail.clone(),
                                        identity::<List<Lexeme>>(List::cons(
                                            Lexeme::Atom(
                                                LexKind::PunctTok,
                                                identity::<List<u8>>(crate::Bytes::spelling_view(
                                                    cs.clone(),
                                                    s.clone(),
                                                )),
                                            ),
                                            acc.clone(),
                                        )),
                                        stk.clone(),
                                    )
                                }
                            }
                            Option::Some(d) => lx_scan(
                                match ((fuel, <BigInt as One>::one().clone())) {
                                    (m, n) => {
                                        if (m <= n) {
                                            BigInt::ZERO
                                        } else {
                                            m - n
                                        }
                                    }
                                },
                                tail.clone(),
                                identity::<List<Lexeme>>(List::nil()),
                                identity::<List<(Delim, List<Lexeme>)>>(List::cons(
                                    (d, acc.clone()),
                                    stk.clone(),
                                )),
                            ),
                            _ => panic!("non-exhaustive match"),
                        },
                        Option::Some((LexKind::CommentTok, (_, tail))) => lx_scan(
                            match ((fuel, <BigInt as One>::one().clone())) {
                                (m, n) => {
                                    if (m <= n) {
                                        BigInt::ZERO
                                    } else {
                                        m - n
                                    }
                                }
                            },
                            tail.clone(),
                            acc.clone(),
                            stk.clone(),
                        ),
                        _ => panic!("non-exhaustive match"),
                    }
                }
            }
        }
        _ => panic!("non-exhaustive match"),
    }
}

pub fn lex_text(cs: List<u8>) -> Option<List<Lexeme>> {
    let src = match (lx_strip(
        identity::<List<u8>>(List::literal(b"\xef\xbb\xbf")),
        cs.clone(),
    )) {
        Option::<List<u8>>::None => cs.clone(),
        Option::Some(rest) => rest.clone(),
        _ => panic!("non-exhaustive match"),
    };
    lx_scan(
        crate::Bytes::text_length(src.clone()),
        src.clone(),
        identity::<List<Lexeme>>(List::nil()),
        identity::<List<(Delim, List<Lexeme>)>>(List::nil()),
    )
}

pub fn token_names(x0: Lexeme) -> List<List<u8>> {
    match (x0) {
        Lexeme::Atom(LexKind::NameTok, s) => identity::<List<List<u8>>>(List::cons(
            if (hd(s.clone()) == b'\'') {
                tl(s.clone())
            } else {
                s.clone()
            },
            identity::<List<List<u8>>>(List::nil()),
        )),
        Lexeme::Atom(LexKind::LiteralTok, _) => identity::<List<List<u8>>>(List::nil()),
        Lexeme::Atom(LexKind::PunctTok, _) => identity::<List<List<u8>>>(List::nil()),
        Lexeme::Atom(LexKind::CommentTok, _) => identity::<List<List<u8>>>(List::nil()),
        Lexeme::Group(_, p0) => {
            let ts = *p0;
            maps(
                Rc::new(move |a: Lexeme| -> List<List<u8>> { token_names(a.clone()) })
                    as Rc<dyn Fn(Lexeme) -> List<List<u8>>>,
                ts.clone(),
            )
        }
    }
}

pub fn source_bytes(cs: List<u8>) -> List<u8> {
    identity::<List<u8>>(cs.clone())
}

pub fn source_chars(bs: List<u8>) -> List<u8> {
    identity::<List<u8>>(crate::Bytes::contiguous(bs.clone()))
}

pub fn intern_tokens(tab: Symtab, ts: List<Lexeme>) -> Option<Symtab> {
    fold(
        Rc::new(
            move |s: List<u8>, state: Option<Symtab>| -> Option<Symtab> {
                crate::runtime::Option::bind_borrowed(
                    &state.clone(),
                    ({
                        let s_cap = s.clone();
                        Rc::new(move |t: Symtab| -> Option<Symtab> {
                            crate::runtime::Option::map_option_borrowed(
                                Rc::new(move |a: (Symtab, u64)| -> Symtab {
                                    crate::runtime::Product_Type::fst_borrowed(&a.clone())
                                })
                                    as Rc<dyn Fn((Symtab, u64)) -> Symtab>,
                                &intern(t.clone(), source_bytes(s_cap.clone())),
                            )
                        })
                    }) as Rc<dyn Fn(Symtab) -> Option<Symtab>>,
                )
            },
        ) as Rc<dyn Fn(List<u8>, Option<Symtab>) -> Option<Symtab>>,
        identity::<List<List<u8>>>(List::cons(
            identity::<List<u8>>(List::nil()),
            maps(
                Rc::new(move |a: Lexeme| -> List<List<u8>> { token_names(a.clone()) })
                    as Rc<dyn Fn(Lexeme) -> List<List<u8>>>,
                ts.clone(),
            ),
        )),
        Option::Some(tab.clone()),
    )
}
