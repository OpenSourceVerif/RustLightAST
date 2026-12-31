use ::std::convert::identity;
use crate::Arith::nat_of_char;
use crate::Bytes::List;
use crate::Fun::comp;
use crate::Fun::id;
use crate::HOL::Equal;
use crate::List::append;
use crate::List::concat;
use crate::List::filter;
use crate::List::foldr;
use crate::List::list_all;
use crate::List::mapa;
use crate::List::maps;
use crate::List::null;
use crate::List::remdups;
use crate::Option::bind;
use crate::Option::map_option;
use crate::Product_Type::fst;
use crate::Product_Type::map_prod;
use crate::Product_Type::snd;
use crate::RustLight::Option;
use crate::Set::bot_set;
use crate::Set::insert;
use crate::ast::*;
use crate::ast::Arm;
use crate::ast::Attr;
use crate::ast::Blk;
use crate::ast::Bop;
use crate::ast::Crate;
use crate::ast::Ekind;
use crate::ast::Expr;
use crate::ast::Fields;
use crate::ast::FnDecl;
use crate::ast::FnSig;
use crate::ast::Ident;
use crate::ast::IntTy;
use crate::ast::Item;
use crate::ast::LintSettings;
use crate::ast::Lit;
use crate::ast::Lt;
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
use crate::ast::Vis;
use std::rc::Rc;
pub fn frontend_byte(n: num_bigint::BigInt) -> u8 {
    crate::Arith::char_of_nat(n.clone())
}

pub fn frontend_byte_value(b: u8) -> num_bigint::BigInt {
    nat_of_char(b)
}

pub fn pat_bindings(x0: Pat) -> List<Ident> {
    crate::util::pat_bindings_borrowed(&x0)
}

pub(crate) fn pat_bindings_borrowed(x0: &Pat) -> List<Ident> {
    match (x0) {
        Pat::PWild => identity::<List<Ident>>(List::nil()),
        Pat::PRawIdent(s) => identity::<List<Ident>>(List::cons(
            Ident::Raw(*s),
            identity::<List<Ident>>(List::nil()),
        )),
        Pat::PVar(_, x) => identity::<List<Ident>>(List::cons(
            (*x).clone(),
            identity::<List<Ident>>(List::nil()),
        )),
        Pat::PAt(_, x, p0) => {
            let p = &(**p0);
            identity::<List<Ident>>(List::cons(
                (*x).clone(),
                crate::util::pat_bindings_borrowed(&(*p).clone()),
            ))
        }
        Pat::PLit(_) => identity::<List<Ident>>(List::nil()),
        Pat::PRef(_, p0) => {
            let p = &(**p0);
            crate::util::pat_bindings_borrowed(&(*p).clone())
        }
        Pat::PTuple(p0) => {
            let ps = &(**p0);
            maps(
                Rc::new(move |a: Pat| -> List<Ident> {
                    crate::util::pat_bindings_borrowed(&a.clone())
                }) as Rc<dyn Fn(Pat) -> List<Ident>>,
                (*ps).clone(),
            )
        }
        Pat::PCtor(_, p0) => {
            let ps = &(**p0);
            match (crate::runtime::Option::map_option_borrowed(
                Rc::new(move |a: List<Pat>| -> List<List<Ident>> {
                    mapa(
                        Rc::new(move |aa: Pat| -> List<Ident> {
                            crate::util::pat_bindings_borrowed(&aa.clone())
                        }) as Rc<dyn Fn(Pat) -> List<Ident>>,
                        a.clone(),
                    )
                }) as Rc<dyn Fn(List<Pat>) -> List<List<Ident>>>,
                &(*ps).clone(),
            )) {
                Option::None => identity::<List<Ident>>(List::nil()),
                Option::Some(a) => concat(a.clone()),
                _ => panic!("non-exhaustive match"),
            }
        }
        Pat::PAssocUnit(_, _, _) => identity::<List<Ident>>(List::nil()),
        Pat::PStruct(_, p0, _) => {
            let fs = &(**p0);
            maps(
                Rc::new(move |a: (u64, List<Ident>)| -> List<Ident> {
                    crate::runtime::Product_Type::snd_borrowed(&a.clone())
                }) as Rc<dyn Fn((u64, List<Ident>)) -> List<Ident>>,
                mapa(
                    Rc::new(move |a: (u64, Pat)| -> (u64, List<Ident>) {
                        map_prod(
                            Rc::new(move |aa: u64| -> u64 { id(aa) }) as Rc<dyn Fn(u64) -> u64>,
                            Rc::new(move |aa: Pat| -> List<Ident> {
                                crate::util::pat_bindings_borrowed(&aa.clone())
                            }) as Rc<dyn Fn(Pat) -> List<Ident>>,
                            a.clone(),
                        )
                    }) as Rc<dyn Fn((u64, Pat)) -> (u64, List<Ident>)>,
                    (*fs).clone(),
                ),
            )
        }
        Pat::POr(p0) => {
            let ps = &(**p0);
            remdups(maps(
                Rc::new(move |a: Pat| -> List<Ident> {
                    crate::util::pat_bindings_borrowed(&a.clone())
                }) as Rc<dyn Fn(Pat) -> List<Ident>>,
                (*ps).clone(),
            ))
        }
        Pat::PRange(_, _, _) => identity::<List<Ident>>(List::nil()),
    }
}

pub fn option_list<A>(x0: Option<A>) -> List<A>
where
    A: Clone + 'static,
{
    crate::util::option_list_borrowed::<A>(&x0)
}

pub(crate) fn option_list_borrowed<A>(x0: &Option<A>) -> List<A>
where
    A: Clone + 'static,
{
    match (x0) {
        Option::None => identity::<List<A>>(List::nil()),
        Option::Some(x) => {
            identity::<List<A>>(List::cons((*x).clone(), identity::<List<A>>(List::nil())))
        }
    }
}

pub fn outside(bound_names: List<Ident>) -> Rc<dyn Fn(List<Ident>) -> List<Ident>> {
    {
        let bound_names_cap = bound_names.clone();
        Rc::new(move |a: List<Ident>| -> List<Ident> {
            filter(
                {
                    let bound_names_cap_cap = bound_names_cap.clone();
                    Rc::new(move |x: Ident| -> bool {
                        !crate::List::member(bound_names_cap_cap.clone(), x.clone())
                    }) as Rc<dyn Fn(Ident) -> bool>
                },
                a.clone(),
            )
        }) as Rc<dyn Fn(List<Ident>) -> List<Ident>>
    }
}

pub fn local_fn_names(x0: Stmt) -> List<Ident> {
    match (x0) {
        Stmt::SLocalFn(p0) => {
            let FnDecl::FnDecl(p0a, p0b, p0c, p0d) = *p0;
            {
                let FnSig::FnSig(s, p0e, p0f, p0g, p0h) = p0c;
                identity::<List<Ident>>(List::cons(
                    Ident::Raw(s),
                    identity::<List<Ident>>(List::nil()),
                ))
            }
        }
        Stmt::SLet(p0, p0a, p0b) => identity::<List<Ident>>(List::nil()),
        Stmt::SExpr(p0, p0a) => identity::<List<Ident>>(List::nil()),
        Stmt::SReturn(p0) => identity::<List<Ident>>(List::nil()),
        Stmt::SBreak => identity::<List<Ident>>(List::nil()),
        Stmt::SContinue => identity::<List<Ident>>(List::nil()),
        Stmt::SMacro(p0) => identity::<List<Ident>>(List::nil()),
    }
}

pub fn arg_bindings(x0: FnSig) -> List<Ident> {
    crate::util::arg_bindings_borrowed(&x0)
}

pub(crate) fn arg_bindings_borrowed(x0: &FnSig) -> List<Ident> {
    {
        let FnSig::FnSig(_, _, args, _, _) = x0;
        maps(
            Rc::new(move |a: (Pat, Ty)| -> List<Ident> {
                (*comp(
                    Rc::new(move |aa: Pat| -> List<Ident> {
                        crate::util::pat_bindings_borrowed(&aa.clone())
                    }) as Rc<dyn Fn(Pat) -> List<Ident>>,
                    Rc::new(move |aa: (Pat, Ty)| -> Pat {
                        crate::runtime::Product_Type::fst_borrowed(&aa.clone())
                    }) as Rc<dyn Fn((Pat, Ty)) -> Pat>,
                ))(a.clone())
            }) as Rc<dyn Fn((Pat, Ty)) -> List<Ident>>,
            (*args).clone(),
        )
    }
}

pub fn fv_fn_decl(x0: FnDecl) -> List<Ident> {
    crate::util::fv_fn_decl_borrowed(&x0)
}

pub(crate) fn fv_fn_decl_borrowed(x0: &FnDecl) -> List<Ident> {
    {
        let FnDecl::FnDecl(_, _, siga, p0) = x0;
        {
            let b = &(**p0);
            (*outside(crate::util::arg_bindings_borrowed(&(*siga).clone())))(
                crate::util::fv_blk_borrowed(&(*b).clone()),
            )
        }
    }
}

pub fn fv_blk(x0: Blk) -> List<Ident> {
    crate::util::fv_blk_borrowed(&x0)
}

pub(crate) fn fv_blk_borrowed(x0: &Blk) -> List<Ident> {
    {
        let Blk::Body(p0, p0a) = x0;
        {
            let ss = &(**p0);
            let tail = &(**p0a);
            (*outside(maps(
                Rc::new(move |a: Stmt| -> List<Ident> { local_fn_names(a.clone()) })
                    as Rc<dyn Fn(Stmt) -> List<Ident>>,
                (*ss).clone(),
            )))((*foldr(
                Rc::new(move |a: Stmt, b: List<Ident>| -> List<Ident> {
                    (*(*comp(Rc::new(move |aa: (List<Ident>, List<Ident>)| -> Rc<dyn Fn(List<Ident>) -> List<Ident>> {
                          {
                            let (bound_names, refs) = aa.clone();
                            {
                              let bound_names_cap = bound_names.clone();
                              let refs_cap = refs.clone();
                              Rc::new(move |later: List<Ident>| -> List<Ident> {
                                  append(refs_cap.clone(), (*outside(bound_names_cap.clone()))(later.clone()))
                                }) as Rc<dyn Fn(List<Ident>) -> List<Ident>>
                            }
                          }
                        }) as Rc<dyn Fn((List<Ident>, List<Ident>)) -> Rc<dyn Fn(List<Ident>) -> List<Ident>>>,
                      Rc::new(move |aa: Stmt| -> (List<Ident>, List<Ident>) {
                          crate::util::fv_stmt_borrowed(&aa.clone())
                        }) as Rc<dyn Fn(Stmt) -> (List<Ident>, List<Ident>)>))(a.clone()))(b.clone())
                }) as Rc<dyn Fn(Stmt, List<Ident>) -> List<Ident>>,
                (*ss).clone(),
            ))(concat(crate::util::option_list_borrowed(
                &crate::runtime::Option::map_option_borrowed(
                    Rc::new(move |a: Expr| -> List<Ident> {
                        crate::util::fv_expr_borrowed(&a.clone())
                    }) as Rc<dyn Fn(Expr) -> List<Ident>>,
                    &(*tail).clone(),
                ),
            ))))
        }
    }
}

pub fn fv_stmt(x0: Stmt) -> (List<Ident>, List<Ident>) {
    crate::util::fv_stmt_borrowed(&x0)
}

pub(crate) fn fv_stmt_borrowed(x0: &Stmt) -> (List<Ident>, List<Ident>) {
    match (x0) {
        Stmt::SLet(p, _, p0) => {
            let init = &(**p0);
            (
                crate::util::pat_bindings_borrowed(&(*p).clone()),
                concat(crate::util::option_list_borrowed(
                    &crate::runtime::Option::map_option_borrowed(
                        Rc::new(move |a: Expr| -> List<Ident> {
                            crate::util::fv_expr_borrowed(&a.clone())
                        }) as Rc<dyn Fn(Expr) -> List<Ident>>,
                        &(*init).clone(),
                    ),
                )),
            )
        }
        Stmt::SExpr(p0, _) => {
            let e = &(**p0);
            (
                identity::<List<Ident>>(List::nil()),
                crate::util::fv_expr_borrowed(&(*e).clone()),
            )
        }
        Stmt::SReturn(p0) => {
            let e = &(**p0);
            (
                identity::<List<Ident>>(List::nil()),
                concat(crate::util::option_list_borrowed(
                    &crate::runtime::Option::map_option_borrowed(
                        Rc::new(move |a: Expr| -> List<Ident> {
                            crate::util::fv_expr_borrowed(&a.clone())
                        }) as Rc<dyn Fn(Expr) -> List<Ident>>,
                        &(*e).clone(),
                    ),
                )),
            )
        }
        Stmt::SBreak => (
            identity::<List<Ident>>(List::nil()),
            identity::<List<Ident>>(List::nil()),
        ),
        Stmt::SContinue => (
            identity::<List<Ident>>(List::nil()),
            identity::<List<Ident>>(List::nil()),
        ),
        Stmt::SLocalFn(p0) => {
            let f = &(**p0);
            (
                identity::<List<Ident>>(List::nil()),
                crate::util::fv_fn_decl_borrowed(&(*f).clone()),
            )
        }
        Stmt::SMacro(_) => (
            identity::<List<Ident>>(List::nil()),
            identity::<List<Ident>>(List::nil()),
        ),
    }
}

pub fn fv_expr(x0: Expr) -> List<Ident> {
    crate::util::fv_expr_borrowed(&x0)
}

pub(crate) fn fv_expr_borrowed(x0: &Expr) -> List<Ident> {
    {
        let Expr::Expr(p0, _) = x0;
        {
            let k = &(**p0);
            fv_ekind((*k).clone())
        }
    }
}

pub fn fv_ekind(x0: Ekind) -> List<Ident> {
    match (x0) {
        Ekind::ELit(_) => identity::<List<Ident>>(List::nil()),
        Ekind::EVar(x) => match (x.clone()) {
            Ident::Raw(_) => {
                identity::<List<Ident>>(List::cons(x.clone(), identity::<List<Ident>>(List::nil())))
            }
            Ident::Local(_, _) => {
                identity::<List<Ident>>(List::cons(x.clone(), identity::<List<Ident>>(List::nil())))
            }
            Ident::Global(_, _) => identity::<List<Ident>>(List::nil()),
            Ident::Gen(_) => {
                identity::<List<Ident>>(List::cons(x.clone(), identity::<List<Ident>>(List::nil())))
            }
        },
        Ekind::EPath(_, _) => identity::<List<Ident>>(List::nil()),
        Ekind::EAssocPath(_, _, _) => identity::<List<Ident>>(List::nil()),
        Ekind::ETuple(p0) => {
            let es = *p0;
            maps(
                Rc::new(move |a: Expr| -> List<Ident> { crate::util::fv_expr_borrowed(&a.clone()) })
                    as Rc<dyn Fn(Expr) -> List<Ident>>,
                es.clone(),
            )
        }
        Ekind::EArray(p0) => {
            let es = *p0;
            maps(
                Rc::new(move |a: Expr| -> List<Ident> { crate::util::fv_expr_borrowed(&a.clone()) })
                    as Rc<dyn Fn(Expr) -> List<Ident>>,
                es.clone(),
            )
        }
        Ekind::ECtor(_, _, p0) => {
            let es = *p0;
            maps(
                Rc::new(move |a: Expr| -> List<Ident> { crate::util::fv_expr_borrowed(&a.clone()) })
                    as Rc<dyn Fn(Expr) -> List<Ident>>,
                es.clone(),
            )
        }
        Ekind::EStruct(_, _, p0) => {
            let fs = *p0;
            maps(
                Rc::new(move |a: (u64, List<Ident>)| -> List<Ident> {
                    crate::runtime::Product_Type::snd_borrowed(&a.clone())
                }) as Rc<dyn Fn((u64, List<Ident>)) -> List<Ident>>,
                mapa(
                    Rc::new(move |a: (u64, Expr)| -> (u64, List<Ident>) {
                        map_prod(
                            Rc::new(move |aa: u64| -> u64 { id(aa) }) as Rc<dyn Fn(u64) -> u64>,
                            Rc::new(move |aa: Expr| -> List<Ident> {
                                crate::util::fv_expr_borrowed(&aa.clone())
                            }) as Rc<dyn Fn(Expr) -> List<Ident>>,
                            a.clone(),
                        )
                    }) as Rc<dyn Fn((u64, Expr)) -> (u64, List<Ident>)>,
                    fs.clone(),
                ),
            )
        }
        Ekind::EField(p0, _) => {
            let e = *p0;
            crate::util::fv_expr_borrowed(&e.clone())
        }
        Ekind::EIndex(p0, p0a) => {
            let e = *p0;
            let i = *p0a;
            append(
                crate::util::fv_expr_borrowed(&e.clone()),
                crate::util::fv_expr_borrowed(&i.clone()),
            )
        }
        Ekind::EUnOp(_, p0) => {
            let e = *p0;
            crate::util::fv_expr_borrowed(&e.clone())
        }
        Ekind::EBinOp(_, p0, p0a) => {
            let ea = *p0;
            let e = *p0a;
            append(
                crate::util::fv_expr_borrowed(&ea.clone()),
                crate::util::fv_expr_borrowed(&e.clone()),
            )
        }
        Ekind::ECast(p0, _) => {
            let e = *p0;
            crate::util::fv_expr_borrowed(&e.clone())
        }
        Ekind::EBorrow(_, p0) => {
            let e = *p0;
            crate::util::fv_expr_borrowed(&e.clone())
        }
        Ekind::ECall(p0, _, p0a) => {
            let e = *p0;
            let args = *p0a;
            append(
                crate::util::fv_expr_borrowed(&e.clone()),
                maps(
                    Rc::new(move |a: Expr| -> List<Ident> {
                        crate::util::fv_expr_borrowed(&a.clone())
                    }) as Rc<dyn Fn(Expr) -> List<Ident>>,
                    args.clone(),
                ),
            )
        }
        Ekind::EMethod(p0, _, _, p0a, _) => {
            let e = *p0;
            let args = *p0a;
            append(
                crate::util::fv_expr_borrowed(&e.clone()),
                maps(
                    Rc::new(move |a: Expr| -> List<Ident> {
                        crate::util::fv_expr_borrowed(&a.clone())
                    }) as Rc<dyn Fn(Expr) -> List<Ident>>,
                    args.clone(),
                ),
            )
        }
        Ekind::ETraitCall(_, _, _, _, p0) => {
            let args = *p0;
            maps(
                Rc::new(move |a: Expr| -> List<Ident> { crate::util::fv_expr_borrowed(&a.clone()) })
                    as Rc<dyn Fn(Expr) -> List<Ident>>,
                args.clone(),
            )
        }
        Ekind::EIdentity(_, _, p0) => {
            let e = *p0;
            crate::util::fv_expr_borrowed(&e.clone())
        }
        Ekind::EBoxNew(_, p0) => {
            let e = *p0;
            crate::util::fv_expr_borrowed(&e.clone())
        }
        Ekind::ERcNew(_, p0) => {
            let e = *p0;
            crate::util::fv_expr_borrowed(&e.clone())
        }
        Ekind::EPanic(_) => identity::<List<Ident>>(List::nil()),
        Ekind::EClosure(_, args, _, p0) => {
            let e = *p0;
            (*outside(maps(
                Rc::new(move |a: (Pat, Option<Ty>)| -> List<Ident> {
                    (*comp(
                        Rc::new(move |aa: Pat| -> List<Ident> {
                            crate::util::pat_bindings_borrowed(&aa.clone())
                        }) as Rc<dyn Fn(Pat) -> List<Ident>>,
                        Rc::new(move |aa: (Pat, Option<Ty>)| -> Pat {
                            crate::runtime::Product_Type::fst_borrowed(&aa.clone())
                        }) as Rc<dyn Fn((Pat, Option<Ty>)) -> Pat>,
                    ))(a.clone())
                }) as Rc<dyn Fn((Pat, Option<Ty>)) -> List<Ident>>,
                args.clone(),
            )))(crate::util::fv_expr_borrowed(&e.clone()))
        }
        Ekind::EBlock(p0) => {
            let b = *p0;
            crate::util::fv_blk_borrowed(&b.clone())
        }
        Ekind::EIf(p0, p0a, p0b) => {
            let c = *p0;
            let b = *p0a;
            let alt = *p0b;
            append(
                crate::util::fv_expr_borrowed(&c.clone()),
                append(
                    crate::util::fv_blk_borrowed(&b.clone()),
                    concat(crate::util::option_list_borrowed(
                        &crate::runtime::Option::map_option_borrowed(
                            Rc::new(move |a: Expr| -> List<Ident> {
                                crate::util::fv_expr_borrowed(&a.clone())
                            }) as Rc<dyn Fn(Expr) -> List<Ident>>,
                            &alt.clone(),
                        ),
                    )),
                ),
            )
        }
        Ekind::EIfLet(p, p0, p0a, p0b) => {
            let c = *p0;
            let b = *p0a;
            let alt = *p0b;
            append(
                crate::util::fv_expr_borrowed(&c.clone()),
                append(
                    (*outside(crate::util::pat_bindings_borrowed(&p.clone())))(
                        crate::util::fv_blk_borrowed(&b.clone()),
                    ),
                    concat(crate::util::option_list_borrowed(
                        &crate::runtime::Option::map_option_borrowed(
                            Rc::new(move |a: Expr| -> List<Ident> {
                                crate::util::fv_expr_borrowed(&a.clone())
                            }) as Rc<dyn Fn(Expr) -> List<Ident>>,
                            &alt.clone(),
                        ),
                    )),
                ),
            )
        }
        Ekind::EIfLetChain(p0, p0a, p0b) => {
            let cs = *p0;
            let b = *p0a;
            let alt = *p0b;
            append(
                (*foldr(
                    Rc::new(
                        move |a: (Option<Pat>, Expr), ba: List<Ident>| -> List<Ident> {
                            (*(*comp(Rc::new(move |aa: (List<Ident>, List<Ident>)| -> Rc<dyn Fn(List<Ident>) -> List<Ident>> {
                          {
                            let (bound_names, refs) = aa.clone();
                            {
                              let bound_names_cap = bound_names.clone();
                              let refs_cap = refs.clone();
                              Rc::new(move |later: List<Ident>| -> List<Ident> {
                                  append(refs_cap.clone(), (*outside(bound_names_cap.clone()))(later.clone()))
                                }) as Rc<dyn Fn(List<Ident>) -> List<Ident>>
                            }
                          }
                        }) as Rc<dyn Fn((List<Ident>, List<Ident>)) -> Rc<dyn Fn(List<Ident>) -> List<Ident>>>,
                      Rc::new(move |aa: (Option<Pat>, Expr)| -> (List<Ident>,
                          List<Ident>) {
                          map_prod(Rc::new(move |ab: Option<Pat>| -> List<Ident> {
                                match (ab.clone()) {
                                  Option::None => identity::<List<Ident>>(List::nil()),
                                  Option::Some(ac) => crate::util::pat_bindings_borrowed(&ac.clone())
                                }
                              }) as Rc<dyn Fn(Option<Pat>) -> List<Ident>>, Rc::new(move |ab: Expr| -> List<Ident> {
                                crate::util::fv_expr_borrowed(&ab.clone())
                              }) as Rc<dyn Fn(Expr) -> List<Ident>>, aa.clone())
                        }) as Rc<dyn Fn((Option<Pat>, Expr)) -> (List<Ident>,
                        List<Ident>)>))(a.clone()))(ba.clone())
                        },
                    )
                        as Rc<dyn Fn((Option<Pat>, Expr), List<Ident>) -> List<Ident>>,
                    cs.clone(),
                ))(crate::util::fv_blk_borrowed(&b.clone())),
                concat(crate::util::option_list_borrowed(
                    &crate::runtime::Option::map_option_borrowed(
                        Rc::new(move |a: Expr| -> List<Ident> {
                            crate::util::fv_expr_borrowed(&a.clone())
                        }) as Rc<dyn Fn(Expr) -> List<Ident>>,
                        &alt.clone(),
                    ),
                )),
            )
        }
        Ekind::EMatch(p0, p0a) => {
            let e = *p0;
            let arms = *p0a;
            append(
                crate::util::fv_expr_borrowed(&e.clone()),
                maps(
                    Rc::new(move |a: Arm| -> List<Ident> {
                        crate::util::fv_arm_borrowed(&a.clone())
                    }) as Rc<dyn Fn(Arm) -> List<Ident>>,
                    arms.clone(),
                ),
            )
        }
        Ekind::ELoop(p0) => {
            let b = *p0;
            crate::util::fv_blk_borrowed(&b.clone())
        }
        Ekind::EWhile(p0, p0a) => {
            let c = *p0;
            let b = *p0a;
            append(
                crate::util::fv_expr_borrowed(&c.clone()),
                crate::util::fv_blk_borrowed(&b.clone()),
            )
        }
        Ekind::EAssign(p0, p0a) => {
            let e = *p0;
            let rhs = *p0a;
            append(
                crate::util::fv_expr_borrowed(&e.clone()),
                crate::util::fv_expr_borrowed(&rhs.clone()),
            )
        }
        Ekind::EAssignOp(_, p0, p0a) => {
            let e = *p0;
            let rhs = *p0a;
            append(
                crate::util::fv_expr_borrowed(&e.clone()),
                crate::util::fv_expr_borrowed(&rhs.clone()),
            )
        }
    }
}

pub fn fv_arm(x0: Arm) -> List<Ident> {
    crate::util::fv_arm_borrowed(&x0)
}

pub(crate) fn fv_arm_borrowed(x0: &Arm) -> List<Ident> {
    {
        let Arm::Arm(p, p0, p0a) = x0;
        {
            let guard = &(**p0);
            let e = &(**p0a);
            (*outside(crate::util::pat_bindings_borrowed(&(*p).clone())))(append(
                concat(crate::util::option_list_borrowed(
                    &crate::runtime::Option::map_option_borrowed(
                        Rc::new(move |a: Expr| -> List<Ident> {
                            crate::util::fv_expr_borrowed(&a.clone())
                        }) as Rc<dyn Fn(Expr) -> List<Ident>>,
                        &(*guard).clone(),
                    ),
                )),
                crate::util::fv_expr_borrowed(&(*e).clone()),
            ))
        }
    }
}

pub fn all_opt<A>(f: Rc<dyn Fn(A) -> bool>, x: Option<A>) -> bool
where
    A: Clone + 'static,
{
    match (x.clone()) {
        Option::None => true,
        Option::Some(a) => (*f)(a.clone()),
    }
}

pub fn map_fn_decl(f: Rc<dyn Fn(Expr) -> Expr>, x1: FnDecl) -> FnDecl {
    {
        let (fa, FnDecl::FnDecl(attrs, v, siga, p0)) = (f, x1);
        {
            let b = *p0;
            FnDecl::FnDecl(
                attrs.clone(),
                v,
                siga.clone(),
                Box::new(map_blk(fa, b.clone())),
            )
        }
    }
}

pub fn map_blk(f: Rc<dyn Fn(Expr) -> Expr>, x1: Blk) -> Blk {
    {
        let (fa, Blk::Body(p0, p0a)) = (f, x1);
        {
            let ss = *p0;
            let tail = *p0a;
            Blk::Body(
                Box::new(mapa(
                    {
                        let fa_cap = fa.clone();
                        Rc::new(move |a: Stmt| -> Stmt {
                            crate::util::map_stmt_borrowed(fa_cap.clone(), &a.clone())
                        }) as Rc<dyn Fn(Stmt) -> Stmt>
                    },
                    ss.clone(),
                )),
                Box::new(crate::runtime::Option::map_option_borrowed(
                    {
                        Rc::new(move |a: Expr| -> Expr { map_expr(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> Expr>
                    },
                    &tail.clone(),
                )),
            )
        }
    }
}

pub fn map_stmt(f: Rc<dyn Fn(Expr) -> Expr>, x1: Stmt) -> Stmt {
    crate::util::map_stmt_borrowed(f, &x1)
}

pub(crate) fn map_stmt_borrowed(f: Rc<dyn Fn(Expr) -> Expr>, x1: &Stmt) -> Stmt {
    match ((f, x1)) {
        (fa, Stmt::SLet(p, ann, p0)) => {
            let init = &(**p0);
            Stmt::SLet(
                (*p).clone(),
                (*ann).clone(),
                Box::new(crate::runtime::Option::map_option_borrowed(
                    {
                        Rc::new(move |a: Expr| -> Expr { map_expr(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> Expr>
                    },
                    &(*init).clone(),
                )),
            )
        }
        (fa, Stmt::SExpr(p0, semi)) => {
            let e = &(**p0);
            Stmt::SExpr(Box::new(map_expr(fa, (*e).clone())), *semi)
        }
        (fa, Stmt::SReturn(p0)) => {
            let e = &(**p0);
            Stmt::SReturn(Box::new(crate::runtime::Option::map_option_borrowed(
                {
                    Rc::new(move |a: Expr| -> Expr { map_expr(fa.clone(), a.clone()) })
                        as Rc<dyn Fn(Expr) -> Expr>
                },
                &(*e).clone(),
            )))
        }
        (_, Stmt::SBreak) => Stmt::SBreak,
        (_, Stmt::SContinue) => Stmt::SContinue,
        (fa, Stmt::SLocalFn(p0)) => {
            let decl = &(**p0);
            Stmt::SLocalFn(Box::new(map_fn_decl(fa, (*decl).clone())))
        }
        (_, Stmt::SMacro(m)) => Stmt::SMacro((*m).clone()),
    }
}

pub fn map_expr(f: Rc<dyn Fn(Expr) -> Expr>, x1: Expr) -> Expr {
    {
        let (fa, Expr::Expr(p0, ann)) = (f, x1);
        {
            let k = *p0;
            (*fa)(Expr::Expr(
                Box::new(map_ekind(fa.clone(), k.clone())),
                ann.clone(),
            ))
        }
    }
}

pub fn map_ekind(f: Rc<dyn Fn(Expr) -> Expr>, x1: Ekind) -> Ekind {
    match ((f, x1)) {
        (_, Ekind::ELit(l)) => Ekind::ELit(l.clone()),
        (_, Ekind::EVar(x)) => Ekind::EVar(x.clone()),
        (_, Ekind::EPath(path, ts)) => Ekind::EPath(path.clone(), ts.clone()),
        (_, Ekind::EAssocPath(p, ts, n)) => Ekind::EAssocPath(p.clone(), ts.clone(), n),
        (fa, Ekind::ETuple(p0)) => {
            let es = *p0;
            Ekind::ETuple(Box::new(mapa(
                {
                    Rc::new(move |a: Expr| -> Expr { map_expr(fa.clone(), a.clone()) })
                        as Rc<dyn Fn(Expr) -> Expr>
                },
                es.clone(),
            )))
        }
        (fa, Ekind::EArray(p0)) => {
            let es = *p0;
            Ekind::EArray(Box::new(mapa(
                {
                    Rc::new(move |a: Expr| -> Expr { map_expr(fa.clone(), a.clone()) })
                        as Rc<dyn Fn(Expr) -> Expr>
                },
                es.clone(),
            )))
        }
        (fa, Ekind::ECtor(path, ts, p0)) => {
            let es = *p0;
            Ekind::ECtor(
                path.clone(),
                ts.clone(),
                Box::new(mapa(
                    {
                        Rc::new(move |a: Expr| -> Expr { map_expr(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> Expr>
                    },
                    es.clone(),
                )),
            )
        }
        (fa, Ekind::EStruct(path, ts, p0)) => {
            let fs = *p0;
            Ekind::EStruct(
                path.clone(),
                ts.clone(),
                Box::new(mapa(
                    {
                        Rc::new(move |a: (u64, Expr)| -> (u64, Expr) {
                            map_prod(
                                Rc::new(move |aa: u64| -> u64 { id(aa) }) as Rc<dyn Fn(u64) -> u64>,
                                {
                                    let fa_cap_cap = fa.clone();
                                    Rc::new(move |aa: Expr| -> Expr {
                                        map_expr(fa_cap_cap.clone(), aa.clone())
                                    })
                                        as Rc<dyn Fn(Expr) -> Expr>
                                },
                                a.clone(),
                            )
                        }) as Rc<dyn Fn((u64, Expr)) -> (u64, Expr)>
                    },
                    fs.clone(),
                )),
            )
        }
        (fa, Ekind::EField(p0, fld)) => {
            let e = *p0;
            Ekind::EField(Box::new(map_expr(fa, e.clone())), fld)
        }
        (fa, Ekind::EIndex(p0, p0a)) => {
            let e = *p0;
            let i = *p0a;
            Ekind::EIndex(
                Box::new(map_expr(fa.clone(), e.clone())),
                Box::new(map_expr(fa, i.clone())),
            )
        }
        (fa, Ekind::EUnOp(opr, p0)) => {
            let e = *p0;
            Ekind::EUnOp(opr, Box::new(map_expr(fa, e.clone())))
        }
        (fa, Ekind::EBinOp(opr, p0, p0a)) => {
            let ea = *p0;
            let e = *p0a;
            Ekind::EBinOp(
                opr,
                Box::new(map_expr(fa.clone(), ea.clone())),
                Box::new(map_expr(fa, e.clone())),
            )
        }
        (fa, Ekind::ECast(p0, t)) => {
            let e = *p0;
            Ekind::ECast(Box::new(map_expr(fa, e.clone())), t.clone())
        }
        (fa, Ekind::EBorrow(m, p0)) => {
            let e = *p0;
            Ekind::EBorrow(m, Box::new(map_expr(fa, e.clone())))
        }
        (fa, Ekind::ECall(p0, ts, p0a)) => {
            let e = *p0;
            let args = *p0a;
            Ekind::ECall(
                Box::new(map_expr(fa.clone(), e.clone())),
                ts.clone(),
                Box::new(mapa(
                    {
                        Rc::new(move |a: Expr| -> Expr { map_expr(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> Expr>
                    },
                    args.clone(),
                )),
            )
        }
        (fa, Ekind::EMethod(p0, s, ts, p0a, target)) => {
            let e = *p0;
            let args = *p0a;
            Ekind::EMethod(
                Box::new(map_expr(fa.clone(), e.clone())),
                s,
                ts.clone(),
                Box::new(mapa(
                    {
                        Rc::new(move |a: Expr| -> Expr { map_expr(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> Expr>
                    },
                    args.clone(),
                )),
                target.clone(),
            )
        }
        (fa, Ekind::ETraitCall(tr, t, s, ts, p0)) => {
            let args = *p0;
            Ekind::ETraitCall(
                tr.clone(),
                t.clone(),
                s,
                ts.clone(),
                Box::new(mapa(
                    {
                        Rc::new(move |a: Expr| -> Expr { map_expr(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> Expr>
                    },
                    args.clone(),
                )),
            )
        }
        (fa, Ekind::EIdentity(p, ts, p0)) => {
            let e = *p0;
            Ekind::EIdentity(p.clone(), ts.clone(), Box::new(map_expr(fa, e.clone())))
        }
        (fa, Ekind::EBoxNew(p, p0)) => {
            let e = *p0;
            Ekind::EBoxNew(p.clone(), Box::new(map_expr(fa, e.clone())))
        }
        (fa, Ekind::ERcNew(p, p0)) => {
            let e = *p0;
            Ekind::ERcNew(p.clone(), Box::new(map_expr(fa, e.clone())))
        }
        (_, Ekind::EPanic(msg)) => Ekind::EPanic(msg.clone()),
        (fa, Ekind::EClosure(mv, args, ret, p0)) => {
            let e = *p0;
            Ekind::EClosure(
                mv,
                args.clone(),
                ret.clone(),
                Box::new(map_expr(fa, e.clone())),
            )
        }
        (fa, Ekind::EBlock(p0)) => {
            let b = *p0;
            Ekind::EBlock(Box::new(map_blk(fa, b.clone())))
        }
        (fa, Ekind::EIf(p0, p0a, p0b)) => {
            let c = *p0;
            let b = *p0a;
            let alt = *p0b;
            Ekind::EIf(
                Box::new(map_expr(fa.clone(), c.clone())),
                Box::new(map_blk(fa.clone(), b.clone())),
                Box::new(crate::runtime::Option::map_option_borrowed(
                    {
                        Rc::new(move |a: Expr| -> Expr { map_expr(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> Expr>
                    },
                    &alt.clone(),
                )),
            )
        }
        (fa, Ekind::EIfLet(p, p0, p0a, p0b)) => {
            let c = *p0;
            let b = *p0a;
            let alt = *p0b;
            Ekind::EIfLet(
                p.clone(),
                Box::new(map_expr(fa.clone(), c.clone())),
                Box::new(map_blk(fa.clone(), b.clone())),
                Box::new(crate::runtime::Option::map_option_borrowed(
                    {
                        Rc::new(move |a: Expr| -> Expr { map_expr(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> Expr>
                    },
                    &alt.clone(),
                )),
            )
        }
        (fa, Ekind::EIfLetChain(p0, p0a, p0b)) => {
            let cs = *p0;
            let b = *p0a;
            let alt = *p0b;
            Ekind::EIfLetChain(
                Box::new(mapa(
                    {
                        let fa_cap = fa.clone();
                        Rc::new(move |a: (Option<Pat>, Expr)| -> (Option<Pat>, Expr) {
                            map_prod(
                                Rc::new(move |aa: Option<Pat>| -> Option<Pat> { id(aa.clone()) })
                                    as Rc<dyn Fn(Option<Pat>) -> Option<Pat>>,
                                {
                                    let fa_cap_cap = fa_cap.clone();
                                    Rc::new(move |aa: Expr| -> Expr {
                                        map_expr(fa_cap_cap.clone(), aa.clone())
                                    })
                                        as Rc<dyn Fn(Expr) -> Expr>
                                },
                                a.clone(),
                            )
                        })
                            as Rc<dyn Fn((Option<Pat>, Expr)) -> (Option<Pat>, Expr)>
                    },
                    cs.clone(),
                )),
                Box::new(map_blk(fa.clone(), b.clone())),
                Box::new(crate::runtime::Option::map_option_borrowed(
                    {
                        Rc::new(move |a: Expr| -> Expr { map_expr(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> Expr>
                    },
                    &alt.clone(),
                )),
            )
        }
        (fa, Ekind::EMatch(p0, p0a)) => {
            let e = *p0;
            let arms = *p0a;
            Ekind::EMatch(
                Box::new(map_expr(fa.clone(), e.clone())),
                Box::new(mapa(
                    {
                        Rc::new(move |a: Arm| -> Arm { map_arm(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Arm) -> Arm>
                    },
                    arms.clone(),
                )),
            )
        }
        (fa, Ekind::ELoop(p0)) => {
            let b = *p0;
            Ekind::ELoop(Box::new(map_blk(fa, b.clone())))
        }
        (fa, Ekind::EWhile(p0, p0a)) => {
            let c = *p0;
            let b = *p0a;
            Ekind::EWhile(
                Box::new(map_expr(fa.clone(), c.clone())),
                Box::new(map_blk(fa, b.clone())),
            )
        }
        (fa, Ekind::EAssign(p0, p0a)) => {
            let e = *p0;
            let rhs = *p0a;
            Ekind::EAssign(
                Box::new(map_expr(fa.clone(), e.clone())),
                Box::new(map_expr(fa, rhs.clone())),
            )
        }
        (fa, Ekind::EAssignOp(op, p0, p0a)) => {
            let e = *p0;
            let rhs = *p0a;
            Ekind::EAssignOp(
                op,
                Box::new(map_expr(fa.clone(), e.clone())),
                Box::new(map_expr(fa, rhs.clone())),
            )
        }
    }
}

pub fn map_arm(f: Rc<dyn Fn(Expr) -> Expr>, x1: Arm) -> Arm {
    {
        let (fa, Arm::Arm(p, p0, p0a)) = (f, x1);
        {
            let guard = *p0;
            let e = *p0a;
            Arm::Arm(
                p.clone(),
                Box::new(crate::runtime::Option::map_option_borrowed(
                    {
                        let fa_cap = fa.clone();
                        Rc::new(move |a: Expr| -> Expr { map_expr(fa_cap.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> Expr>
                    },
                    &guard.clone(),
                )),
                Box::new(map_expr(fa, e.clone())),
            )
        }
    }
}

pub fn fold_fn_decl<A>(f: Rc<dyn Fn(Expr, List<A>) -> A>, x1: FnDecl) -> List<A>
where
    A: Clone + 'static,
{
    {
        let (fa, FnDecl::FnDecl(_, _, _, p0)) = (f, x1);
        {
            let b = *p0;
            fold_blk(fa, b.clone())
        }
    }
}

pub fn fold_blk<A>(f: Rc<dyn Fn(Expr, List<A>) -> A>, x1: Blk) -> List<A>
where
    A: Clone + 'static,
{
    {
        let (fa, Blk::Body(p0, p0a)) = (f, x1);
        {
            let ss = *p0;
            let tail = *p0a;
            append(
                maps(
                    {
                        let fa_cap = fa.clone();
                        Rc::new(move |a: Stmt| -> List<A> {
                            crate::util::fold_stmt_borrowed(fa_cap.clone(), &a.clone())
                        }) as Rc<dyn Fn(Stmt) -> List<A>>
                    },
                    ss.clone(),
                ),
                crate::util::option_list_borrowed(&crate::runtime::Option::map_option_borrowed(
                    {
                        Rc::new(move |a: Expr| -> A { fold_expr(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> A>
                    },
                    &tail.clone(),
                )),
            )
        }
    }
}

pub fn fold_stmt<A>(f: Rc<dyn Fn(Expr, List<A>) -> A>, x1: Stmt) -> List<A>
where
    A: Clone + 'static,
{
    crate::util::fold_stmt_borrowed::<A>(f, &x1)
}

pub(crate) fn fold_stmt_borrowed<A>(f: Rc<dyn Fn(Expr, List<A>) -> A>, x1: &Stmt) -> List<A>
where
    A: Clone + 'static,
{
    match ((f, x1)) {
        (fa, Stmt::SLet(_, _, p0)) => {
            let init = &(**p0);
            crate::util::option_list_borrowed(&crate::runtime::Option::map_option_borrowed(
                {
                    Rc::new(move |a: Expr| -> A { fold_expr(fa.clone(), a.clone()) })
                        as Rc<dyn Fn(Expr) -> A>
                },
                &(*init).clone(),
            ))
        }
        (fa, Stmt::SExpr(p0, _)) => {
            let e = &(**p0);
            identity::<List<A>>(List::cons(
                fold_expr(fa, (*e).clone()),
                identity::<List<A>>(List::nil()),
            ))
        }
        (fa, Stmt::SReturn(p0)) => {
            let e = &(**p0);
            crate::util::option_list_borrowed(&crate::runtime::Option::map_option_borrowed(
                {
                    Rc::new(move |a: Expr| -> A { fold_expr(fa.clone(), a.clone()) })
                        as Rc<dyn Fn(Expr) -> A>
                },
                &(*e).clone(),
            ))
        }
        (_, Stmt::SBreak) => identity::<List<A>>(List::nil()),
        (_, Stmt::SContinue) => identity::<List<A>>(List::nil()),
        (fa, Stmt::SLocalFn(p0)) => {
            let decl = &(**p0);
            fold_fn_decl(fa, (*decl).clone())
        }
        (_, Stmt::SMacro(_)) => identity::<List<A>>(List::nil()),
    }
}

pub fn fold_expr<A>(f: Rc<dyn Fn(Expr, List<A>) -> A>, x1: Expr) -> A
where
    A: Clone + 'static,
{
    {
        let (fa, Expr::Expr(p0, ann)) = (f, x1);
        {
            let k = *p0;
            (*fa)(
                Expr::Expr(Box::new(k.clone()), ann.clone()),
                crate::util::fold_ekind_borrowed(fa.clone(), &k.clone()),
            )
        }
    }
}

pub fn fold_ekind<A>(f: Rc<dyn Fn(Expr, List<A>) -> A>, x1: Ekind) -> List<A>
where
    A: Clone + 'static,
{
    crate::util::fold_ekind_borrowed::<A>(f, &x1)
}

pub(crate) fn fold_ekind_borrowed<A>(f: Rc<dyn Fn(Expr, List<A>) -> A>, x1: &Ekind) -> List<A>
where
    A: Clone + 'static,
{
    match ((f, x1)) {
        (_, Ekind::ELit(_)) => identity::<List<A>>(List::nil()),
        (_, Ekind::EVar(_)) => identity::<List<A>>(List::nil()),
        (_, Ekind::EPath(_, _)) => identity::<List<A>>(List::nil()),
        (_, Ekind::EAssocPath(_, _, _)) => identity::<List<A>>(List::nil()),
        (fa, Ekind::ETuple(p0)) => {
            let es = &(**p0);
            mapa(
                {
                    Rc::new(move |a: Expr| -> A { fold_expr(fa.clone(), a.clone()) })
                        as Rc<dyn Fn(Expr) -> A>
                },
                (*es).clone(),
            )
        }
        (fa, Ekind::EArray(p0)) => {
            let es = &(**p0);
            mapa(
                {
                    Rc::new(move |a: Expr| -> A { fold_expr(fa.clone(), a.clone()) })
                        as Rc<dyn Fn(Expr) -> A>
                },
                (*es).clone(),
            )
        }
        (fa, Ekind::ECtor(_, _, p0)) => {
            let es = &(**p0);
            mapa(
                {
                    Rc::new(move |a: Expr| -> A { fold_expr(fa.clone(), a.clone()) })
                        as Rc<dyn Fn(Expr) -> A>
                },
                (*es).clone(),
            )
        }
        (fa, Ekind::EStruct(_, _, p0)) => {
            let fs = &(**p0);
            mapa(
                Rc::new(move |a: (u64, A)| -> A {
                    crate::runtime::Product_Type::snd_borrowed(&a.clone())
                }) as Rc<dyn Fn((u64, A)) -> A>,
                mapa(
                    {
                        Rc::new(move |a: (u64, Expr)| -> (u64, A) {
                            map_prod(
                                Rc::new(move |aa: u64| -> u64 { id(aa) }) as Rc<dyn Fn(u64) -> u64>,
                                {
                                    let fa_cap_cap = fa.clone();
                                    Rc::new(move |aa: Expr| -> A {
                                        fold_expr(fa_cap_cap.clone(), aa.clone())
                                    }) as Rc<dyn Fn(Expr) -> A>
                                },
                                a.clone(),
                            )
                        }) as Rc<dyn Fn((u64, Expr)) -> (u64, A)>
                    },
                    (*fs).clone(),
                ),
            )
        }
        (fa, Ekind::EField(p0, _)) => {
            let e = &(**p0);
            identity::<List<A>>(List::cons(
                fold_expr(fa, (*e).clone()),
                identity::<List<A>>(List::nil()),
            ))
        }
        (fa, Ekind::EIndex(p0, p0a)) => {
            let e = &(**p0);
            let i = &(**p0a);
            identity::<List<A>>(List::cons(
                fold_expr(fa.clone(), (*e).clone()),
                identity::<List<A>>(List::cons(
                    fold_expr(fa, (*i).clone()),
                    identity::<List<A>>(List::nil()),
                )),
            ))
        }
        (fa, Ekind::EUnOp(_, p0)) => {
            let e = &(**p0);
            identity::<List<A>>(List::cons(
                fold_expr(fa, (*e).clone()),
                identity::<List<A>>(List::nil()),
            ))
        }
        (fa, Ekind::EBinOp(_, p0, p0a)) => {
            let ea = &(**p0);
            let e = &(**p0a);
            identity::<List<A>>(List::cons(
                fold_expr(fa.clone(), (*ea).clone()),
                identity::<List<A>>(List::cons(
                    fold_expr(fa, (*e).clone()),
                    identity::<List<A>>(List::nil()),
                )),
            ))
        }
        (fa, Ekind::ECast(p0, _)) => {
            let e = &(**p0);
            identity::<List<A>>(List::cons(
                fold_expr(fa, (*e).clone()),
                identity::<List<A>>(List::nil()),
            ))
        }
        (fa, Ekind::EBorrow(_, p0)) => {
            let e = &(**p0);
            identity::<List<A>>(List::cons(
                fold_expr(fa, (*e).clone()),
                identity::<List<A>>(List::nil()),
            ))
        }
        (fa, Ekind::ECall(p0, _, p0a)) => {
            let e = &(**p0);
            let args = &(**p0a);
            identity::<List<A>>(List::cons(
                fold_expr(fa.clone(), (*e).clone()),
                mapa(
                    {
                        Rc::new(move |a: Expr| -> A { fold_expr(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> A>
                    },
                    (*args).clone(),
                ),
            ))
        }
        (fa, Ekind::EMethod(p0, _, _, p0a, _)) => {
            let e = &(**p0);
            let args = &(**p0a);
            identity::<List<A>>(List::cons(
                fold_expr(fa.clone(), (*e).clone()),
                mapa(
                    {
                        Rc::new(move |a: Expr| -> A { fold_expr(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> A>
                    },
                    (*args).clone(),
                ),
            ))
        }
        (fa, Ekind::ETraitCall(_, _, _, _, p0)) => {
            let args = &(**p0);
            mapa(
                {
                    Rc::new(move |a: Expr| -> A { fold_expr(fa.clone(), a.clone()) })
                        as Rc<dyn Fn(Expr) -> A>
                },
                (*args).clone(),
            )
        }
        (fa, Ekind::EIdentity(_, _, p0)) => {
            let e = &(**p0);
            identity::<List<A>>(List::cons(
                fold_expr(fa, (*e).clone()),
                identity::<List<A>>(List::nil()),
            ))
        }
        (fa, Ekind::EBoxNew(_, p0)) => {
            let e = &(**p0);
            identity::<List<A>>(List::cons(
                fold_expr(fa, (*e).clone()),
                identity::<List<A>>(List::nil()),
            ))
        }
        (fa, Ekind::ERcNew(_, p0)) => {
            let e = &(**p0);
            identity::<List<A>>(List::cons(
                fold_expr(fa, (*e).clone()),
                identity::<List<A>>(List::nil()),
            ))
        }
        (_, Ekind::EPanic(_)) => identity::<List<A>>(List::nil()),
        (fa, Ekind::EClosure(_, _, _, p0)) => {
            let e = &(**p0);
            identity::<List<A>>(List::cons(
                fold_expr(fa, (*e).clone()),
                identity::<List<A>>(List::nil()),
            ))
        }
        (fa, Ekind::EBlock(p0)) => {
            let b = &(**p0);
            fold_blk(fa, (*b).clone())
        }
        (fa, Ekind::EIf(p0, p0a, p0b)) => {
            let c = &(**p0);
            let b = &(**p0a);
            let alt = &(**p0b);
            identity::<List<A>>(List::cons(
                fold_expr(fa.clone(), (*c).clone()),
                append(
                    fold_blk(fa.clone(), (*b).clone()),
                    crate::util::option_list_borrowed(
                        &crate::runtime::Option::map_option_borrowed(
                            {
                                Rc::new(move |a: Expr| -> A { fold_expr(fa.clone(), a.clone()) })
                                    as Rc<dyn Fn(Expr) -> A>
                            },
                            &(*alt).clone(),
                        ),
                    ),
                ),
            ))
        }
        (fa, Ekind::EIfLet(_, p0, p0a, p0b)) => {
            let c = &(**p0);
            let b = &(**p0a);
            let alt = &(**p0b);
            identity::<List<A>>(List::cons(
                fold_expr(fa.clone(), (*c).clone()),
                append(
                    fold_blk(fa.clone(), (*b).clone()),
                    crate::util::option_list_borrowed(
                        &crate::runtime::Option::map_option_borrowed(
                            {
                                Rc::new(move |a: Expr| -> A { fold_expr(fa.clone(), a.clone()) })
                                    as Rc<dyn Fn(Expr) -> A>
                            },
                            &(*alt).clone(),
                        ),
                    ),
                ),
            ))
        }
        (fa, Ekind::EIfLetChain(p0, p0a, p0b)) => {
            let cs = &(**p0);
            let b = &(**p0a);
            let alt = &(**p0b);
            append(
                mapa(
                    Rc::new(move |a: (Option<Pat>, A)| -> A {
                        crate::runtime::Product_Type::snd_borrowed(&a.clone())
                    }) as Rc<dyn Fn((Option<Pat>, A)) -> A>,
                    mapa(
                        {
                            let fa_cap = fa.clone();
                            Rc::new(move |a: (Option<Pat>, Expr)| -> (Option<Pat>, A) {
                                map_prod(
                                    Rc::new(move |aa: Option<Pat>| -> Option<Pat> {
                                        id(aa.clone())
                                    })
                                        as Rc<dyn Fn(Option<Pat>) -> Option<Pat>>,
                                    {
                                        let fa_cap_cap = fa_cap.clone();
                                        Rc::new(move |aa: Expr| -> A {
                                            fold_expr(fa_cap_cap.clone(), aa.clone())
                                        })
                                            as Rc<dyn Fn(Expr) -> A>
                                    },
                                    a.clone(),
                                )
                            })
                                as Rc<dyn Fn((Option<Pat>, Expr)) -> (Option<Pat>, A)>
                        },
                        (*cs).clone(),
                    ),
                ),
                append(
                    fold_blk(fa.clone(), (*b).clone()),
                    crate::util::option_list_borrowed(
                        &crate::runtime::Option::map_option_borrowed(
                            {
                                Rc::new(move |a: Expr| -> A { fold_expr(fa.clone(), a.clone()) })
                                    as Rc<dyn Fn(Expr) -> A>
                            },
                            &(*alt).clone(),
                        ),
                    ),
                ),
            )
        }
        (fa, Ekind::EMatch(p0, p0a)) => {
            let e = &(**p0);
            let arms = &(**p0a);
            identity::<List<A>>(List::cons(
                fold_expr(fa.clone(), (*e).clone()),
                maps(
                    {
                        Rc::new(move |a: Arm| -> List<A> { fold_arm(fa.clone(), a.clone()) })
                            as Rc<dyn Fn(Arm) -> List<A>>
                    },
                    (*arms).clone(),
                ),
            ))
        }
        (fa, Ekind::ELoop(p0)) => {
            let b = &(**p0);
            fold_blk(fa, (*b).clone())
        }
        (fa, Ekind::EWhile(p0, p0a)) => {
            let c = &(**p0);
            let b = &(**p0a);
            identity::<List<A>>(List::cons(
                fold_expr(fa.clone(), (*c).clone()),
                fold_blk(fa, (*b).clone()),
            ))
        }
        (fa, Ekind::EAssign(p0, p0a)) => {
            let e = &(**p0);
            let rhs = &(**p0a);
            identity::<List<A>>(List::cons(
                fold_expr(fa.clone(), (*e).clone()),
                identity::<List<A>>(List::cons(
                    fold_expr(fa, (*rhs).clone()),
                    identity::<List<A>>(List::nil()),
                )),
            ))
        }
        (fa, Ekind::EAssignOp(_, p0, p0a)) => {
            let e = &(**p0);
            let rhs = &(**p0a);
            identity::<List<A>>(List::cons(
                fold_expr(fa.clone(), (*e).clone()),
                identity::<List<A>>(List::cons(
                    fold_expr(fa, (*rhs).clone()),
                    identity::<List<A>>(List::nil()),
                )),
            ))
        }
    }
}

pub fn fold_arm<A>(f: Rc<dyn Fn(Expr, List<A>) -> A>, x1: Arm) -> List<A>
where
    A: Clone + 'static,
{
    {
        let (fa, Arm::Arm(_, p0, p0a)) = (f, x1);
        {
            let guard = *p0;
            let e = *p0a;
            append(
                crate::util::option_list_borrowed(&crate::runtime::Option::map_option_borrowed(
                    {
                        let fa_cap = fa.clone();
                        Rc::new(move |a: Expr| -> A { fold_expr(fa_cap.clone(), a.clone()) })
                            as Rc<dyn Fn(Expr) -> A>
                    },
                    &guard.clone(),
                )),
                identity::<List<A>>(List::cons(
                    fold_expr(fa, e.clone()),
                    identity::<List<A>>(List::nil()),
                )),
            )
        }
    }
}

pub fn free_vars(e: Expr) -> List<Ident> {
    remdups(crate::util::fv_expr_borrowed(&e.clone()))
}

pub fn is_method(x0: Item) -> bool {
    crate::util::is_method_borrowed(&x0)
}

pub(crate) fn is_method_borrowed(x0: &Item) -> bool {
    match (x0) {
        Item::IFn(_) => true,
        Item::IStruct(_, _, _, _, _, _) => false,
        Item::IEnum(_, _, _, _, _, _) => false,
        Item::ITrait(_, _, _, _, _, _, _) => false,
        Item::IImpl(_, _, _, _, _, _) => false,
        Item::IAlias(_, _, _, _, _) => false,
        Item::IConst(_, _, _, _) => false,
        Item::IUse(_, _) => false,
        Item::IMacro(_) => false,
        Item::IMod(_, _, _) => false,
        Item::IAttributed(_, _) => false,
        Item::IModuleLints(_, _) => false,
    }
}

pub fn wf_mono_ty(x0: Ty) -> bool {
    crate::util::wf_mono_ty_borrowed(&x0)
}

pub(crate) fn wf_mono_ty_borrowed(x0: &Ty) -> bool {
    match (x0) {
        Ty::TyUnit => true,
        Ty::TyBool => true,
        Ty::TyInt(_) => true,
        Ty::TyNever => true,
        Ty::TyTuple(p0) => {
            let ts = &(**p0);
            list_all(
                Rc::new(move |a: Ty| -> bool { crate::util::wf_mono_ty_borrowed(&a.clone()) })
                    as Rc<dyn Fn(Ty) -> bool>,
                (*ts).clone(),
            )
        }
        Ty::TyRef(_, _, p0) => {
            let t = &(**p0);
            crate::util::wf_mono_ty_borrowed(&(*t).clone())
        }
        Ty::TyBox(p0) => {
            let t = &(**p0);
            crate::util::wf_mono_ty_borrowed(&(*t).clone())
        }
        Ty::TyRc(p0) => {
            let t = &(**p0);
            crate::util::wf_mono_ty_borrowed(&(*t).clone())
        }
        Ty::TyContainer(_, k, p0) => {
            let t = &(**p0);
            !crate::util::equal_container_kind_borrowed(k, &crate::ast::ContainerKind::CPhantom)
                && crate::util::wf_mono_ty_borrowed(&(*t).clone())
        }
        Ty::TyAdt(_, p0) => {
            let ts = &(**p0);
            null((*ts).clone())
        }
        Ty::TyBigInt => false,
        Ty::TyStr => false,
        Ty::TyDynFn(_, _) => false,
        Ty::TyPhantom(_) => false,
        Ty::TySlice(_) => false,
        Ty::TyArray(_, _) => false,
        Ty::TyVar(_) => false,
        Ty::TySelf => false,
        Ty::TyInfer => false,
    }
}

pub fn mono_annotation(k: Ekind, t: Ty) -> bool {
    match (t.clone()) {
        Ty::TyUnit => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyBool => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyInt(_) => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyBigInt => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyStr => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyNever => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyTuple(_) => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyRef(_, _, _) => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyBox(_) => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyRc(_) => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyDynFn(p0, p0a) => {
            let args = *p0;
            let ret = *p0a;
            (match (k.clone()) {
                crate::ast::Ekind::ELit(_) => false,
                crate::ast::Ekind::EVar(crate::ast::Ident::Raw(_)) => false,
                crate::ast::Ekind::EVar(crate::ast::Ident::Local(_, _)) => false,
                crate::ast::Ekind::EVar(crate::ast::Ident::Global(_, _)) => true,
                crate::ast::Ekind::EVar(crate::ast::Ident::Gen(_)) => false,
                crate::ast::Ekind::EPath(_, xs) => match (crate::Bytes::uncons(xs.clone())) {
                    crate::RustLight::Option::None => true,
                    crate::RustLight::Option::Some((_, _)) => false,
                },
                crate::ast::Ekind::EAssocPath(_, _, _) => false,
                crate::ast::Ekind::ETuple(_) => false,
                crate::ast::Ekind::EArray(_) => false,
                crate::ast::Ekind::ECtor(_, _, _) => false,
                crate::ast::Ekind::EStruct(_, _, _) => false,
                crate::ast::Ekind::EField(_, _) => false,
                crate::ast::Ekind::EIndex(_, _) => false,
                crate::ast::Ekind::EUnOp(_, _) => false,
                crate::ast::Ekind::EBinOp(_, _, _) => false,
                crate::ast::Ekind::ECast(_, _) => false,
                crate::ast::Ekind::EBorrow(_, _) => false,
                crate::ast::Ekind::ECall(_, _, _) => false,
                crate::ast::Ekind::EMethod(_, _, _, _, _) => false,
                crate::ast::Ekind::ETraitCall(_, _, _, _, _) => false,
                crate::ast::Ekind::EIdentity(_, _, _) => false,
                crate::ast::Ekind::EBoxNew(_, _) => false,
                crate::ast::Ekind::ERcNew(_, _) => false,
                crate::ast::Ekind::EPanic(_) => false,
                crate::ast::Ekind::EClosure(_, _, _, _) => false,
                crate::ast::Ekind::EBlock(_) => false,
                crate::ast::Ekind::EIf(_, _, _) => false,
                crate::ast::Ekind::EIfLet(_, _, _, _) => false,
                crate::ast::Ekind::EIfLetChain(_, _, _) => false,
                crate::ast::Ekind::EMatch(_, _) => false,
                crate::ast::Ekind::ELoop(_) => false,
                crate::ast::Ekind::EWhile(_, _) => false,
                crate::ast::Ekind::EAssign(_, _) => false,
                crate::ast::Ekind::EAssignOp(_, _, _) => false,
            }) && (crate::List::list_all(
                ::std::rc::Rc::new(move |a: crate::ast::Ty| -> bool {
                    crate::util::wf_mono_ty_borrowed(&a.clone())
                }) as ::std::rc::Rc<dyn Fn(crate::ast::Ty) -> bool>,
                args.clone(),
            ) && crate::util::wf_mono_ty_borrowed(&ret.clone()))
        }
        Ty::TyPhantom(_) => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyAdt(_, _) => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TySlice(_) => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyArray(_, _) => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyVar(_) => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TySelf => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyInfer => crate::util::wf_mono_ty_borrowed(&t.clone()),
        Ty::TyContainer(_, _, _) => crate::util::wf_mono_ty_borrowed(&t.clone()),
    }
}

pub fn wf_mono_lit(x0: Lit) -> bool {
    crate::util::wf_mono_lit_borrowed(&x0)
}

pub(crate) fn wf_mono_lit_borrowed(x0: &Lit) -> bool {
    match (x0) {
        Lit::LUnit => true,
        Lit::LBool(_) => true,
        Lit::LInt(_, _) => true,
        Lit::LByte(_) => true,
        Lit::LChar(_) => false,
        Lit::LStr(_) => false,
        Lit::LByteStr(_) => false,
    }
}

pub fn wf_mono_pat(x0: Pat) -> bool {
    crate::util::wf_mono_pat_borrowed(&x0)
}

pub(crate) fn wf_mono_pat_borrowed(x0: &Pat) -> bool {
    match (x0) {
        Pat::PWild => true,
        Pat::PRawIdent(_) => true,
        Pat::PVar(_, _) => true,
        Pat::PAt(_, _, p0) => {
            let p = &(**p0);
            crate::util::wf_mono_pat_borrowed(&(*p).clone())
        }
        Pat::PLit(l) => crate::util::wf_mono_lit_borrowed(&(*l).clone()),
        Pat::PRef(_, p0) => {
            let p = &(**p0);
            crate::util::wf_mono_pat_borrowed(&(*p).clone())
        }
        Pat::PTuple(p0) => {
            let ps = &(**p0);
            list_all(
                Rc::new(move |a: Pat| -> bool { crate::util::wf_mono_pat_borrowed(&a.clone()) })
                    as Rc<dyn Fn(Pat) -> bool>,
                (*ps).clone(),
            )
        }
        Pat::PCtor(_, p0) => {
            let ps = &(**p0);
            all_opt(
                Rc::new(move |a: List<Pat>| -> bool {
                    list_all(
                        Rc::new(move |aa: Pat| -> bool {
                            crate::util::wf_mono_pat_borrowed(&aa.clone())
                        }) as Rc<dyn Fn(Pat) -> bool>,
                        a.clone(),
                    )
                }) as Rc<dyn Fn(List<Pat>) -> bool>,
                (*ps).clone(),
            )
        }
        Pat::PAssocUnit(_, _, _) => false,
        Pat::PStruct(_, p0, _) => {
            let fs = &(**p0);
            list_all(
                Rc::new(move |a: (u64, Pat)| -> bool {
                    {
                        let (_, aa) = a.clone();
                        crate::util::wf_mono_pat_borrowed(&aa.clone())
                    }
                }) as Rc<dyn Fn((u64, Pat)) -> bool>,
                (*fs).clone(),
            )
        }
        Pat::POr(p0) => {
            let ps = &(**p0);
            list_all(
                Rc::new(move |a: Pat| -> bool { crate::util::wf_mono_pat_borrowed(&a.clone()) })
                    as Rc<dyn Fn(Pat) -> bool>,
                (*ps).clone(),
            )
        }
        Pat::PRange(lo, _, hi) => {
            all_opt(
                ::std::rc::Rc::new(move |a: crate::ast::Lit| -> bool {
                    crate::util::wf_mono_lit_borrowed(&a.clone())
                }) as ::std::rc::Rc<dyn Fn(crate::ast::Lit) -> bool>,
                (*lo).clone(),
            ) && all_opt(
                ::std::rc::Rc::new(move |a: crate::ast::Lit| -> bool {
                    crate::util::wf_mono_lit_borrowed(&a.clone())
                }) as ::std::rc::Rc<dyn Fn(crate::ast::Lit) -> bool>,
                (*hi).clone(),
            )
        }
    }
}

pub fn wf_mono_fn_sig(x0: FnSig) -> bool {
    crate::util::wf_mono_fn_sig_borrowed(&x0)
}

pub(crate) fn wf_mono_fn_sig_borrowed(x0: &FnSig) -> bool {
    {
        let FnSig::FnSig(_, gs, args, ret, ws) = x0;
        crate::List::null((*gs).clone())
            && (crate::List::list_all(
                ::std::rc::Rc::new(move |a: (crate::ast::Pat, crate::ast::Ty)| -> bool {
                    {
                        let (p, t) = a.clone();
                        crate::util::wf_mono_pat_borrowed(&p.clone())
                            && crate::util::wf_mono_ty_borrowed(&t.clone())
                    }
                })
                    as ::std::rc::Rc<dyn Fn((crate::ast::Pat, crate::ast::Ty)) -> bool>,
                (*args).clone(),
            ) && (all_opt(
                ::std::rc::Rc::new(move |a: crate::ast::Ty| -> bool {
                    crate::util::wf_mono_ty_borrowed(&a.clone())
                }) as ::std::rc::Rc<dyn Fn(crate::ast::Ty) -> bool>,
                (*ret).clone(),
            ) && crate::List::null((*ws).clone())))
    }
}

pub fn wf_mono_lint(x0: LintSettings) -> bool {
    crate::util::wf_mono_lint_borrowed(&x0)
}

pub(crate) fn wf_mono_lint_borrowed(x0: &LintSettings) -> bool {
    {
        let LintSettings::LintSettings(ps, _) = x0;
        !crate::List::member(
            (*ps).clone(),
            crate::ast::LintPath::LintPath(::std::convert::identity::<
                crate::Bytes::List<crate::Bytes::List<u8>>,
            >(crate::Bytes::List::cons(
                ::std::convert::identity::<crate::Bytes::List<u8>>(crate::Bytes::List::literal(
                    b"overflowing_literals",
                )),
                ::std::convert::identity::<crate::Bytes::List<crate::Bytes::List<u8>>>(
                    crate::Bytes::List::nil(),
                ),
            ))),
        )
    }
}

pub fn wf_mono_attr(x0: Attr) -> bool {
    crate::util::wf_mono_attr_borrowed(&x0)
}

pub(crate) fn wf_mono_attr_borrowed(x0: &Attr) -> bool {
    match (x0) {
        Attr::Allow(spec) => crate::util::wf_mono_lint_borrowed(&(*spec).clone()),
        Attr::Derive(_) => true,
        Attr::Inline => true,
        Attr::ReprTransparent => true,
        Attr::CfgTest => true,
        Attr::TestAttr => true,
    }
}

pub fn wf_mono_fn_decl(x0: FnDecl) -> bool {
    crate::util::wf_mono_fn_decl_borrowed(&x0)
}

pub(crate) fn wf_mono_fn_decl_borrowed(x0: &FnDecl) -> bool {
    {
        let FnDecl::FnDecl(attrs, _, siga, p0) = x0;
        {
            let b = &(**p0);
            crate::List::list_all(
                ::std::rc::Rc::new(move |a: crate::ast::Attr| -> bool {
                    crate::util::wf_mono_attr_borrowed(&a.clone())
                }) as ::std::rc::Rc<dyn Fn(crate::ast::Attr) -> bool>,
                (*attrs).clone(),
            ) && (crate::util::wf_mono_fn_sig_borrowed(&(*siga).clone())
                && crate::util::wf_mono_blk_borrowed(&(*b).clone()))
        }
    }
}

pub fn wf_mono_blk(x0: Blk) -> bool {
    crate::util::wf_mono_blk_borrowed(&x0)
}

pub(crate) fn wf_mono_blk_borrowed(x0: &Blk) -> bool {
    {
        let Blk::Body(p0, p0a) = x0;
        {
            let ss = &(**p0);
            let tail = &(**p0a);
            crate::List::list_all(
                ::std::rc::Rc::new(move |a: crate::ast::Stmt| -> bool {
                    crate::util::wf_mono_stmt_borrowed(&a.clone())
                }) as ::std::rc::Rc<dyn Fn(crate::ast::Stmt) -> bool>,
                (*ss).clone(),
            ) && all_opt(
                ::std::rc::Rc::new(move |a: crate::ast::Expr| -> bool {
                    crate::util::wf_mono_expr_borrowed(&a.clone())
                }) as ::std::rc::Rc<dyn Fn(crate::ast::Expr) -> bool>,
                (*tail).clone(),
            )
        }
    }
}

pub fn wf_mono_stmt(x0: Stmt) -> bool {
    crate::util::wf_mono_stmt_borrowed(&x0)
}

pub(crate) fn wf_mono_stmt_borrowed(x0: &Stmt) -> bool {
    match (x0) {
        Stmt::SLet(p, ann, p0) => {
            let init = &(**p0);
            crate::util::wf_mono_pat_borrowed(&(*p).clone())
                && (all_opt(
                    ::std::rc::Rc::new(move |a: crate::ast::Ty| -> bool {
                        crate::util::wf_mono_ty_borrowed(&a.clone())
                    }) as ::std::rc::Rc<dyn Fn(crate::ast::Ty) -> bool>,
                    (*ann).clone(),
                ) && all_opt(
                    ::std::rc::Rc::new(move |a: crate::ast::Expr| -> bool {
                        crate::util::wf_mono_expr_borrowed(&a.clone())
                    }) as ::std::rc::Rc<dyn Fn(crate::ast::Expr) -> bool>,
                    (*init).clone(),
                ))
        }
        Stmt::SExpr(p0, _) => {
            let e = &(**p0);
            crate::util::wf_mono_expr_borrowed(&(*e).clone())
        }
        Stmt::SReturn(p0) => {
            let e = &(**p0);
            all_opt(
                Rc::new(move |a: Expr| -> bool { crate::util::wf_mono_expr_borrowed(&a.clone()) })
                    as Rc<dyn Fn(Expr) -> bool>,
                (*e).clone(),
            )
        }
        Stmt::SBreak => false,
        Stmt::SContinue => false,
        Stmt::SLocalFn(p0) => {
            let f = &(**p0);
            crate::util::wf_mono_fn_decl_borrowed(&(*f).clone())
        }
        Stmt::SMacro(_) => false,
    }
}

pub fn wf_mono_expr(x0: Expr) -> bool {
    crate::util::wf_mono_expr_borrowed(&x0)
}

pub(crate) fn wf_mono_expr_borrowed(x0: &Expr) -> bool {
    {
        let Expr::Expr(p0, ann) = x0;
        {
            let k = &(**p0);
            crate::util::wf_mono_ekind_borrowed(&(*k).clone())
                && all_opt(
                    {
                        let k_cap = (*k).clone();
                        ::std::rc::Rc::new(move |a: crate::ast::Ty| -> bool {
                            mono_annotation(k_cap.clone(), a.clone())
                        }) as ::std::rc::Rc<dyn Fn(crate::ast::Ty) -> bool>
                    },
                    (*ann).clone(),
                )
        }
    }
}

pub fn wf_mono_ekind(x0: Ekind) -> bool {
    crate::util::wf_mono_ekind_borrowed(&x0)
}

pub(crate) fn wf_mono_ekind_borrowed(x0: &Ekind) -> bool {
    match (x0) {
        Ekind::ELit(l) => crate::util::wf_mono_lit_borrowed(&(*l).clone()),
        Ekind::EVar(_) => true,
        Ekind::EPath(_, ts) => null((*ts).clone()),
        Ekind::EAssocPath(_, _, _) => false,
        Ekind::ETuple(p0) => {
            let es = &(**p0);
            list_all(
                Rc::new(move |a: Expr| -> bool { crate::util::wf_mono_expr_borrowed(&a.clone()) })
                    as Rc<dyn Fn(Expr) -> bool>,
                (*es).clone(),
            )
        }
        Ekind::EArray(_) => false,
        Ekind::ECtor(_, ts, p0) => {
            let es = &(**p0);
            crate::List::null((*ts).clone())
                && crate::List::list_all(
                    ::std::rc::Rc::new(move |a: crate::ast::Expr| -> bool {
                        crate::util::wf_mono_expr_borrowed(&a.clone())
                    }) as ::std::rc::Rc<dyn Fn(crate::ast::Expr) -> bool>,
                    (*es).clone(),
                )
        }
        Ekind::EStruct(_, ts, p0) => {
            let fs = &(**p0);
            crate::List::null((*ts).clone())
                && crate::List::list_all(
                    ::std::rc::Rc::new(move |a: (u64, crate::ast::Expr)| -> bool {
                        {
                            let (_, aa) = a.clone();
                            crate::util::wf_mono_expr_borrowed(&aa.clone())
                        }
                    })
                        as ::std::rc::Rc<dyn Fn((u64, crate::ast::Expr)) -> bool>,
                    (*fs).clone(),
                )
        }
        Ekind::EField(p0, _) => {
            let e = &(**p0);
            crate::util::wf_mono_expr_borrowed(&(*e).clone())
        }
        Ekind::EIndex(_, _) => false,
        Ekind::EUnOp(_, p0) => {
            let e = &(**p0);
            crate::util::wf_mono_expr_borrowed(&(*e).clone())
        }
        Ekind::EBinOp(_, p0, p0a) => {
            let ea = &(**p0);
            let e = &(**p0a);
            crate::util::wf_mono_expr_borrowed(&(*ea).clone())
                && crate::util::wf_mono_expr_borrowed(&(*e).clone())
        }
        Ekind::ECast(p0, t) => {
            let e = &(**p0);
            crate::util::wf_mono_expr_borrowed(&(*e).clone())
                && crate::util::wf_mono_ty_borrowed(&(*t).clone())
        }
        Ekind::EBorrow(_, p0) => {
            let e = &(**p0);
            crate::util::wf_mono_expr_borrowed(&(*e).clone())
        }
        Ekind::ECall(p0, ts, p0a) => {
            let e = &(**p0);
            let args = &(**p0a);
            crate::util::wf_mono_expr_borrowed(&(*e).clone())
                && (crate::List::null((*ts).clone())
                    && crate::List::list_all(
                        ::std::rc::Rc::new(move |a: crate::ast::Expr| -> bool {
                            crate::util::wf_mono_expr_borrowed(&a.clone())
                        })
                            as ::std::rc::Rc<dyn Fn(crate::ast::Expr) -> bool>,
                        (*args).clone(),
                    ))
        }
        Ekind::EMethod(p0, s, ts, p0a, _) => {
            let e = &(**p0);
            let args = &(**p0a);
            crate::util::wf_mono_expr_borrowed(&(*e).clone())
                && (crate::List::null((*ts).clone())
                    && (*s == crate::util::sym_clone() && crate::List::null((*args).clone())))
        }
        Ekind::ETraitCall(_, _, _, _, _) => false,
        Ekind::EIdentity(_, ts, p0) => {
            let e = &(**p0);
            crate::List::size_list((*ts).clone()) <= num_bigint::BigInt::from(1u8)
                && (crate::List::list_all(
                    ::std::rc::Rc::new(move |a: crate::ast::Ty| -> bool {
                        crate::util::wf_mono_ty_borrowed(&a.clone())
                    }) as ::std::rc::Rc<dyn Fn(crate::ast::Ty) -> bool>,
                    (*ts).clone(),
                ) && crate::util::wf_mono_expr_borrowed(&(*e).clone()))
        }
        Ekind::EBoxNew(_, p0) => {
            let e = &(**p0);
            crate::util::wf_mono_expr_borrowed(&(*e).clone())
        }
        Ekind::ERcNew(_, p0) => {
            let e = &(**p0);
            crate::util::wf_mono_expr_borrowed(&(*e).clone())
        }
        Ekind::EPanic(_) => true,
        Ekind::EClosure(_, _, _, _) => false,
        Ekind::EBlock(p0) => {
            let b = &(**p0);
            crate::util::wf_mono_blk_borrowed(&(*b).clone())
        }
        Ekind::EIf(p0, p0a, p0b) => {
            let c = &(**p0);
            let b = &(**p0a);
            let alt = &(**p0b);
            crate::util::wf_mono_expr_borrowed(&(*c).clone())
                && (crate::util::wf_mono_blk_borrowed(&(*b).clone())
                    && all_opt(
                        ::std::rc::Rc::new(move |a: crate::ast::Expr| -> bool {
                            crate::util::wf_mono_expr_borrowed(&a.clone())
                        })
                            as ::std::rc::Rc<dyn Fn(crate::ast::Expr) -> bool>,
                        (*alt).clone(),
                    ))
        }
        Ekind::EIfLet(p, p0, p0a, p0b) => {
            let c = &(**p0);
            let b = &(**p0a);
            let alt = &(**p0b);
            crate::util::wf_mono_pat_borrowed(&(*p).clone())
                && (crate::util::wf_mono_expr_borrowed(&(*c).clone())
                    && (crate::util::wf_mono_blk_borrowed(&(*b).clone())
                        && all_opt(
                            ::std::rc::Rc::new(move |a: crate::ast::Expr| -> bool {
                                crate::util::wf_mono_expr_borrowed(&a.clone())
                            })
                                as ::std::rc::Rc<dyn Fn(crate::ast::Expr) -> bool>,
                            (*alt).clone(),
                        )))
        }
        Ekind::EIfLetChain(_, _, _) => false,
        Ekind::EMatch(p0, p0a) => {
            let e = &(**p0);
            let arms = &(**p0a);
            crate::util::wf_mono_expr_borrowed(&(*e).clone())
                && crate::List::list_all(
                    ::std::rc::Rc::new(move |a: crate::ast::Arm| -> bool {
                        crate::util::wf_mono_arm_borrowed(&a.clone())
                    }) as ::std::rc::Rc<dyn Fn(crate::ast::Arm) -> bool>,
                    (*arms).clone(),
                )
        }
        Ekind::ELoop(_) => false,
        Ekind::EWhile(_, _) => false,
        Ekind::EAssign(p0, p0a) => {
            let e = &(**p0);
            let rhs = &(**p0a);
            crate::util::wf_mono_expr_borrowed(&(*e).clone())
                && crate::util::wf_mono_expr_borrowed(&(*rhs).clone())
        }
        Ekind::EAssignOp(op, p0, p0a) => {
            let e = &(**p0);
            let rhs = &(**p0a);
            crate::util::compound_operator_borrowed(op)
                && (crate::util::wf_mono_expr_borrowed(&(*e).clone())
                    && crate::util::wf_mono_expr_borrowed(&(*rhs).clone()))
        }
    }
}

pub fn wf_mono_arm(x0: Arm) -> bool {
    crate::util::wf_mono_arm_borrowed(&x0)
}

pub(crate) fn wf_mono_arm_borrowed(x0: &Arm) -> bool {
    {
        let Arm::Arm(p, p0, p0a) = x0;
        {
            let guard = &(**p0);
            let e = &(**p0a);
            crate::util::wf_mono_pat_borrowed(&(*p).clone())
                && (all_opt(
                    ::std::rc::Rc::new(move |a: crate::ast::Expr| -> bool {
                        crate::util::wf_mono_expr_borrowed(&a.clone())
                    }) as ::std::rc::Rc<dyn Fn(crate::ast::Expr) -> bool>,
                    (*guard).clone(),
                ) && crate::util::wf_mono_expr_borrowed(&(*e).clone()))
        }
    }
}

pub fn wf_mono_fields(x0: Fields) -> bool {
    crate::util::wf_mono_fields_borrowed(&x0)
}

pub(crate) fn wf_mono_fields_borrowed(x0: &Fields) -> bool {
    match (x0) {
        Fields::FUnit => true,
        Fields::FTuple(fs) => list_all(
            Rc::new(move |a: (Vis, Ty)| -> bool {
                {
                    let (_, aa) = a.clone();
                    crate::util::wf_mono_ty_borrowed(&aa.clone())
                }
            }) as Rc<dyn Fn((Vis, Ty)) -> bool>,
            (*fs).clone(),
        ),
        Fields::FNamed(fs) => list_all(
            Rc::new(move |a: (Vis, (u64, Ty))| -> bool {
                {
                    let (_, (_, aa)) = a.clone();
                    crate::util::wf_mono_ty_borrowed(&aa.clone())
                }
            }) as Rc<dyn Fn((Vis, (u64, Ty))) -> bool>,
            (*fs).clone(),
        ),
    }
}

pub fn wf_mono_item(x0: Item) -> bool {
    crate::util::wf_mono_item_borrowed(&x0)
}

pub(crate) fn wf_mono_item_borrowed(x0: &Item) -> bool {
    match (x0) {
        Item::IFn(f) => crate::util::wf_mono_fn_decl_borrowed(&(*f).clone()),
        Item::IStruct(_, _, _, gs, ws, fs) => {
            crate::List::null((*gs).clone())
                && (crate::List::null((*ws).clone())
                    && crate::util::wf_mono_fields_borrowed(&(*fs).clone()))
        }
        Item::IEnum(_, _, _, gs, ws, variants) => {
            crate::List::null((*gs).clone())
                && (crate::List::null((*ws).clone())
                    && crate::List::list_all(
                        ::std::rc::Rc::new(move |a: (u64, crate::ast::Fields)| -> bool {
                            {
                                let (_, aa) = a.clone();
                                crate::util::wf_mono_fields_borrowed(&aa.clone())
                            }
                        })
                            as ::std::rc::Rc<dyn Fn((u64, crate::ast::Fields)) -> bool>,
                        (*variants).clone(),
                    ))
        }
        Item::ITrait(_, _, _, _, _, _, _) => false,
        Item::IImpl(attrs, gs, tr, t, ws, p0) => {
            let fns = &(**p0);
            crate::List::list_all(
                ::std::rc::Rc::new(move |a: crate::ast::Attr| -> bool {
                    crate::util::wf_mono_attr_borrowed(&a.clone())
                }) as ::std::rc::Rc<dyn Fn(crate::ast::Attr) -> bool>,
                (*attrs).clone(),
            ) && (crate::List::null((*gs).clone())
                && (crate::runtime::Option::is_none_borrowed(&(*tr).clone())
                    && (crate::util::wf_mono_ty_borrowed(&(*t).clone())
                        && (crate::List::null((*ws).clone())
                            && (crate::List::list_all(
                                ::std::rc::Rc::new(move |a: crate::ast::Item| -> bool {
                                    crate::util::is_method_borrowed(&a.clone())
                                })
                                    as ::std::rc::Rc<dyn Fn(crate::ast::Item) -> bool>,
                                (*fns).clone(),
                            ) && crate::List::list_all(
                                ::std::rc::Rc::new(move |a: crate::ast::Item| -> bool {
                                    crate::util::wf_mono_item_borrowed(&a.clone())
                                })
                                    as ::std::rc::Rc<dyn Fn(crate::ast::Item) -> bool>,
                                (*fns).clone(),
                            ))))))
        }
        Item::IAlias(_, _, gs, ws, t) => {
            crate::List::null((*gs).clone())
                && (crate::List::null((*ws).clone())
                    && crate::util::wf_mono_ty_borrowed(&(*t).clone()))
        }
        Item::IConst(_, _, t, e) => {
            crate::util::wf_mono_ty_borrowed(&(*t).clone())
                && crate::util::wf_mono_expr_borrowed(&(*e).clone())
        }
        Item::IUse(_, _) => true,
        Item::IMod(_, _, p0) => {
            let items = &(**p0);
            all_opt(
                Rc::new(move |a: List<Item>| -> bool {
                    list_all(
                        Rc::new(move |aa: Item| -> bool {
                            crate::util::wf_mono_item_borrowed(&aa.clone())
                        }) as Rc<dyn Fn(Item) -> bool>,
                        a.clone(),
                    )
                }) as Rc<dyn Fn(List<Item>) -> bool>,
                (*items).clone(),
            )
        }
        Item::IMacro(_) => false,
        Item::IAttributed(attrs, p0) => {
            let i = &(**p0);
            crate::List::list_all(
                ::std::rc::Rc::new(move |a: crate::ast::Attr| -> bool {
                    crate::util::wf_mono_attr_borrowed(&a.clone())
                }) as ::std::rc::Rc<dyn Fn(crate::ast::Attr) -> bool>,
                (*attrs).clone(),
            ) && crate::util::wf_mono_item_borrowed(&(*i).clone())
        }
        Item::IModuleLints(lints, p0) => {
            let xs = &(**p0);
            crate::List::list_all(
                ::std::rc::Rc::new(move |a: crate::ast::LintSettings| -> bool {
                    crate::util::wf_mono_lint_borrowed(&a.clone())
                }) as ::std::rc::Rc<dyn Fn(crate::ast::LintSettings) -> bool>,
                (*lints).clone(),
            ) && crate::List::list_all(
                ::std::rc::Rc::new(move |a: crate::ast::Item| -> bool {
                    crate::util::wf_mono_item_borrowed(&a.clone())
                }) as ::std::rc::Rc<dyn Fn(crate::ast::Item) -> bool>,
                (*xs).clone(),
            )
        }
    }
}

pub fn wf_mono_module(x0: Module) -> bool {
    crate::util::wf_mono_module_borrowed(&x0)
}

pub(crate) fn wf_mono_module_borrowed(x0: &Module) -> bool {
    {
        let Module::Module(_, items) = x0;
        list_all(
            Rc::new(move |a: Item| -> bool { crate::util::wf_mono_item_borrowed(&a.clone()) })
                as Rc<dyn Fn(Item) -> bool>,
            (*items).clone(),
        )
    }
}

pub fn wf_mono_crate(x0: Crate) -> bool {
    crate::util::wf_mono_crate_borrowed(&x0)
}

pub(crate) fn wf_mono_crate_borrowed(x0: &Crate) -> bool {
    {
        let Crate::Crate(_, modules) = x0;
        list_all(
            Rc::new(move |a: Module| -> bool { crate::util::wf_mono_module_borrowed(&a.clone()) })
                as Rc<dyn Fn(Module) -> bool>,
            (*modules).clone(),
        )
    }
}

pub fn equal_lex_kind(x0: LexKind, x1: LexKind) -> bool {
    crate::util::equal_lex_kind_borrowed(&x0, &x1)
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

pub fn equal_delim(x0: Delim, x1: Delim) -> bool {
    crate::util::equal_delim_borrowed(&x0, &x1)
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

impl Equal for Lexeme {
    fn equal(x0: Lexeme, x1: Lexeme) -> bool {
        match ((x0, x1)) {
            (Lexeme::Atom(_, _), Lexeme::Group(_, _)) => false,
            (Lexeme::Group(_, _), Lexeme::Atom(_, _)) => false,
            (Lexeme::Group(x21, p0), Lexeme::Group(y21, p0a)) => {
                let x22 = *p0;
                let y22 = *p0a;
                equal_delim(x21, y21)
                    && <crate::Bytes::List<Lexeme> as crate::HOL::Equal>::equal(
                        x22.clone(),
                        y22.clone(),
                    )
            }
            (Lexeme::Atom(x11, x12), Lexeme::Atom(y11, y12)) => {
                equal_lex_kind(x11, y11) && crate::Bytes::text_equal(x12.clone(), y12.clone())
            }
        }
    }
}

pub fn macro_literal_spelling(x0: MacroStringLiteral) -> List<u8> {
    crate::util::macro_literal_spelling_borrowed(&x0)
}

pub(crate) fn macro_literal_spelling_borrowed(x0: &MacroStringLiteral) -> List<u8> {
    {
        let MacroStringLiteral::MacroStringLiteral(x1, _) = x0;
        (*x1).clone()
    }
}

impl Equal for Bop {
    fn equal(x0: Bop, x1: Bop) -> bool {
        match ((x0, x1)) {
            (Bop::OpAnd, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpAnd) => false,
            (Bop::OpGe, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpGe) => false,
            (Bop::OpGt, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpGt) => false,
            (Bop::OpLe, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpLe) => false,
            (Bop::OpLt, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpLt) => false,
            (Bop::OpNe, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpNe) => false,
            (Bop::OpEq, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpEq) => false,
            (Bop::OpShr, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpShr) => false,
            (Bop::OpShl, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpShl) => false,
            (Bop::OpBitXor, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpBitXor) => false,
            (Bop::OpBitOr, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpBitOr) => false,
            (Bop::OpBitAnd, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpBitAnd) => false,
            (Bop::OpRem, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpRem) => false,
            (Bop::OpDiv, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpDiv) => false,
            (Bop::OpMul, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpMul) => false,
            (Bop::OpSub, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpSub) => false,
            (Bop::OpAdd, Bop::OpOr) => false,
            (Bop::OpOr, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpAnd) => false,
            (Bop::OpAnd, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpGe) => false,
            (Bop::OpGe, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpGt) => false,
            (Bop::OpGt, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpLe) => false,
            (Bop::OpLe, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpLt) => false,
            (Bop::OpLt, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpNe) => false,
            (Bop::OpNe, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpEq) => false,
            (Bop::OpEq, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpShr) => false,
            (Bop::OpShr, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpShl) => false,
            (Bop::OpShl, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpBitXor) => false,
            (Bop::OpBitXor, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpBitOr) => false,
            (Bop::OpBitOr, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpBitAnd) => false,
            (Bop::OpBitAnd, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpRem) => false,
            (Bop::OpRem, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpDiv) => false,
            (Bop::OpDiv, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpMul) => false,
            (Bop::OpMul, Bop::OpAdd) => false,
            (Bop::OpAdd, Bop::OpSub) => false,
            (Bop::OpSub, Bop::OpAdd) => false,
            (Bop::OpOr, Bop::OpOr) => true,
            (Bop::OpAnd, Bop::OpAnd) => true,
            (Bop::OpGe, Bop::OpGe) => true,
            (Bop::OpGt, Bop::OpGt) => true,
            (Bop::OpLe, Bop::OpLe) => true,
            (Bop::OpLt, Bop::OpLt) => true,
            (Bop::OpNe, Bop::OpNe) => true,
            (Bop::OpEq, Bop::OpEq) => true,
            (Bop::OpShr, Bop::OpShr) => true,
            (Bop::OpShl, Bop::OpShl) => true,
            (Bop::OpBitXor, Bop::OpBitXor) => true,
            (Bop::OpBitOr, Bop::OpBitOr) => true,
            (Bop::OpBitAnd, Bop::OpBitAnd) => true,
            (Bop::OpRem, Bop::OpRem) => true,
            (Bop::OpDiv, Bop::OpDiv) => true,
            (Bop::OpMul, Bop::OpMul) => true,
            (Bop::OpSub, Bop::OpSub) => true,
            (Bop::OpAdd, Bop::OpAdd) => true,
        }
    }
}

pub fn compound_operator(op: Bop) -> bool {
    crate::util::compound_operator_borrowed(&op)
}

pub(crate) fn compound_operator_borrowed(op: &Bop) -> bool {
    crate::runtime::Set::member_borrowed(
        op,
        &crate::runtime::Set::insert_borrowed(
            &Bop::OpAdd,
            &crate::runtime::Set::insert_borrowed(
                &Bop::OpSub,
                &crate::runtime::Set::insert_borrowed(
                    &Bop::OpMul,
                    &crate::runtime::Set::insert_borrowed(
                        &Bop::OpDiv,
                        &crate::runtime::Set::insert_borrowed(
                            &Bop::OpRem,
                            &crate::runtime::Set::insert_borrowed(
                                &Bop::OpBitAnd,
                                &crate::runtime::Set::insert_borrowed(
                                    &Bop::OpBitOr,
                                    &crate::runtime::Set::insert_borrowed(
                                        &Bop::OpBitXor,
                                        &crate::runtime::Set::insert_borrowed(
                                            &Bop::OpShl,
                                            &crate::runtime::Set::insert_borrowed(
                                                &Bop::OpShr,
                                                &bot_set::<Bop>(),
                                            ),
                                        ),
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

pub fn equal_int_ty(x0: IntTy, x1: IntTy) -> bool {
    crate::util::equal_int_ty_borrowed(&x0, &x1)
}

pub(crate) fn equal_int_ty_borrowed(x0: &IntTy, x1: &IntTy) -> bool {
    match ((x0, x1)) {
        (IntTy::I128, IntTy::Isize) => false,
        (IntTy::Isize, IntTy::I128) => false,
        (IntTy::I64, IntTy::Isize) => false,
        (IntTy::Isize, IntTy::I64) => false,
        (IntTy::I64, IntTy::I128) => false,
        (IntTy::I128, IntTy::I64) => false,
        (IntTy::I32, IntTy::Isize) => false,
        (IntTy::Isize, IntTy::I32) => false,
        (IntTy::I32, IntTy::I128) => false,
        (IntTy::I128, IntTy::I32) => false,
        (IntTy::I32, IntTy::I64) => false,
        (IntTy::I64, IntTy::I32) => false,
        (IntTy::I16, IntTy::Isize) => false,
        (IntTy::Isize, IntTy::I16) => false,
        (IntTy::I16, IntTy::I128) => false,
        (IntTy::I128, IntTy::I16) => false,
        (IntTy::I16, IntTy::I64) => false,
        (IntTy::I64, IntTy::I16) => false,
        (IntTy::I16, IntTy::I32) => false,
        (IntTy::I32, IntTy::I16) => false,
        (IntTy::I8, IntTy::Isize) => false,
        (IntTy::Isize, IntTy::I8) => false,
        (IntTy::I8, IntTy::I128) => false,
        (IntTy::I128, IntTy::I8) => false,
        (IntTy::I8, IntTy::I64) => false,
        (IntTy::I64, IntTy::I8) => false,
        (IntTy::I8, IntTy::I32) => false,
        (IntTy::I32, IntTy::I8) => false,
        (IntTy::I8, IntTy::I16) => false,
        (IntTy::I16, IntTy::I8) => false,
        (IntTy::Usize, IntTy::Isize) => false,
        (IntTy::Isize, IntTy::Usize) => false,
        (IntTy::Usize, IntTy::I128) => false,
        (IntTy::I128, IntTy::Usize) => false,
        (IntTy::Usize, IntTy::I64) => false,
        (IntTy::I64, IntTy::Usize) => false,
        (IntTy::Usize, IntTy::I32) => false,
        (IntTy::I32, IntTy::Usize) => false,
        (IntTy::Usize, IntTy::I16) => false,
        (IntTy::I16, IntTy::Usize) => false,
        (IntTy::Usize, IntTy::I8) => false,
        (IntTy::I8, IntTy::Usize) => false,
        (IntTy::U128, IntTy::Isize) => false,
        (IntTy::Isize, IntTy::U128) => false,
        (IntTy::U128, IntTy::I128) => false,
        (IntTy::I128, IntTy::U128) => false,
        (IntTy::U128, IntTy::I64) => false,
        (IntTy::I64, IntTy::U128) => false,
        (IntTy::U128, IntTy::I32) => false,
        (IntTy::I32, IntTy::U128) => false,
        (IntTy::U128, IntTy::I16) => false,
        (IntTy::I16, IntTy::U128) => false,
        (IntTy::U128, IntTy::I8) => false,
        (IntTy::I8, IntTy::U128) => false,
        (IntTy::U128, IntTy::Usize) => false,
        (IntTy::Usize, IntTy::U128) => false,
        (IntTy::U64, IntTy::Isize) => false,
        (IntTy::Isize, IntTy::U64) => false,
        (IntTy::U64, IntTy::I128) => false,
        (IntTy::I128, IntTy::U64) => false,
        (IntTy::U64, IntTy::I64) => false,
        (IntTy::I64, IntTy::U64) => false,
        (IntTy::U64, IntTy::I32) => false,
        (IntTy::I32, IntTy::U64) => false,
        (IntTy::U64, IntTy::I16) => false,
        (IntTy::I16, IntTy::U64) => false,
        (IntTy::U64, IntTy::I8) => false,
        (IntTy::I8, IntTy::U64) => false,
        (IntTy::U64, IntTy::Usize) => false,
        (IntTy::Usize, IntTy::U64) => false,
        (IntTy::U64, IntTy::U128) => false,
        (IntTy::U128, IntTy::U64) => false,
        (IntTy::U32, IntTy::Isize) => false,
        (IntTy::Isize, IntTy::U32) => false,
        (IntTy::U32, IntTy::I128) => false,
        (IntTy::I128, IntTy::U32) => false,
        (IntTy::U32, IntTy::I64) => false,
        (IntTy::I64, IntTy::U32) => false,
        (IntTy::U32, IntTy::I32) => false,
        (IntTy::I32, IntTy::U32) => false,
        (IntTy::U32, IntTy::I16) => false,
        (IntTy::I16, IntTy::U32) => false,
        (IntTy::U32, IntTy::I8) => false,
        (IntTy::I8, IntTy::U32) => false,
        (IntTy::U32, IntTy::Usize) => false,
        (IntTy::Usize, IntTy::U32) => false,
        (IntTy::U32, IntTy::U128) => false,
        (IntTy::U128, IntTy::U32) => false,
        (IntTy::U32, IntTy::U64) => false,
        (IntTy::U64, IntTy::U32) => false,
        (IntTy::U16, IntTy::Isize) => false,
        (IntTy::Isize, IntTy::U16) => false,
        (IntTy::U16, IntTy::I128) => false,
        (IntTy::I128, IntTy::U16) => false,
        (IntTy::U16, IntTy::I64) => false,
        (IntTy::I64, IntTy::U16) => false,
        (IntTy::U16, IntTy::I32) => false,
        (IntTy::I32, IntTy::U16) => false,
        (IntTy::U16, IntTy::I16) => false,
        (IntTy::I16, IntTy::U16) => false,
        (IntTy::U16, IntTy::I8) => false,
        (IntTy::I8, IntTy::U16) => false,
        (IntTy::U16, IntTy::Usize) => false,
        (IntTy::Usize, IntTy::U16) => false,
        (IntTy::U16, IntTy::U128) => false,
        (IntTy::U128, IntTy::U16) => false,
        (IntTy::U16, IntTy::U64) => false,
        (IntTy::U64, IntTy::U16) => false,
        (IntTy::U16, IntTy::U32) => false,
        (IntTy::U32, IntTy::U16) => false,
        (IntTy::U8, IntTy::Isize) => false,
        (IntTy::Isize, IntTy::U8) => false,
        (IntTy::U8, IntTy::I128) => false,
        (IntTy::I128, IntTy::U8) => false,
        (IntTy::U8, IntTy::I64) => false,
        (IntTy::I64, IntTy::U8) => false,
        (IntTy::U8, IntTy::I32) => false,
        (IntTy::I32, IntTy::U8) => false,
        (IntTy::U8, IntTy::I16) => false,
        (IntTy::I16, IntTy::U8) => false,
        (IntTy::U8, IntTy::I8) => false,
        (IntTy::I8, IntTy::U8) => false,
        (IntTy::U8, IntTy::Usize) => false,
        (IntTy::Usize, IntTy::U8) => false,
        (IntTy::U8, IntTy::U128) => false,
        (IntTy::U128, IntTy::U8) => false,
        (IntTy::U8, IntTy::U64) => false,
        (IntTy::U64, IntTy::U8) => false,
        (IntTy::U8, IntTy::U32) => false,
        (IntTy::U32, IntTy::U8) => false,
        (IntTy::U8, IntTy::U16) => false,
        (IntTy::U16, IntTy::U8) => false,
        (IntTy::Isize, IntTy::Isize) => true,
        (IntTy::I128, IntTy::I128) => true,
        (IntTy::I64, IntTy::I64) => true,
        (IntTy::I32, IntTy::I32) => true,
        (IntTy::I16, IntTy::I16) => true,
        (IntTy::I8, IntTy::I8) => true,
        (IntTy::Usize, IntTy::Usize) => true,
        (IntTy::U128, IntTy::U128) => true,
        (IntTy::U64, IntTy::U64) => true,
        (IntTy::U32, IntTy::U32) => true,
        (IntTy::U16, IntTy::U16) => true,
        (IntTy::U8, IntTy::U8) => true,
    }
}

pub fn equal_container_kind(x0: ContainerKind, x1: ContainerKind) -> bool {
    crate::util::equal_container_kind_borrowed(&x0, &x1)
}

pub(crate) fn equal_container_kind_borrowed(x0: &ContainerKind, x1: &ContainerKind) -> bool {
    match ((x0, x1)) {
        (ContainerKind::CRc, ContainerKind::CPhantom) => false,
        (ContainerKind::CPhantom, ContainerKind::CRc) => false,
        (ContainerKind::CBox, ContainerKind::CPhantom) => false,
        (ContainerKind::CPhantom, ContainerKind::CBox) => false,
        (ContainerKind::CBox, ContainerKind::CRc) => false,
        (ContainerKind::CRc, ContainerKind::CBox) => false,
        (ContainerKind::CPhantom, ContainerKind::CPhantom) => true,
        (ContainerKind::CRc, ContainerKind::CRc) => true,
        (ContainerKind::CBox, ContainerKind::CBox) => true,
    }
}

impl Equal for u64 {
    fn equal(x: u64, y: u64) -> bool {
        x == y
    }
}

impl Equal for Ident {
    fn equal(x0: Ident, x1: Ident) -> bool {
        match ((x0, x1)) {
            (Ident::Global(_, _), Ident::Gen(_)) => false,
            (Ident::Gen(_), Ident::Global(_, _)) => false,
            (Ident::Local(_, _), Ident::Gen(_)) => false,
            (Ident::Gen(_), Ident::Local(_, _)) => false,
            (Ident::Local(_, _), Ident::Global(_, _)) => false,
            (Ident::Global(_, _), Ident::Local(_, _)) => false,
            (Ident::Raw(_), Ident::Gen(_)) => false,
            (Ident::Gen(_), Ident::Raw(_)) => false,
            (Ident::Raw(_), Ident::Global(_, _)) => false,
            (Ident::Global(_, _), Ident::Raw(_)) => false,
            (Ident::Raw(_), Ident::Local(_, _)) => false,
            (Ident::Local(_, _), Ident::Raw(_)) => false,
            (Ident::Gen(x4), Ident::Gen(y4)) => x4 == y4,
            (Ident::Global(x31, x32), Ident::Global(y31, y32)) => {
                x31 == y31
                    && <crate::Bytes::List<u64> as crate::HOL::Equal>::equal(
                        x32.clone(),
                        y32.clone(),
                    )
            }
            (Ident::Local(x21, x22), Ident::Local(y21, y22)) => x21 == y21 && x22 == y22,
            (Ident::Raw(x1a), Ident::Raw(y1)) => x1a == y1,
        }
    }
}

impl Equal for LintPath {
    fn equal(x0: LintPath, x1: LintPath) -> bool {
        {
            let (LintPath::LintPath(x), LintPath::LintPath(ya)) = (x0, x1);
            <List<List<u8>> as Equal>::equal(x.clone(), ya.clone())
        }
    }
}

pub fn symbol_position(x1ca: List<u8>, x2ca: u64, xa: List<List<u8>>) -> Option<(u64, bool)> {
    match (crate::Bytes::uncons(xa.clone())) {
        Option::None => Option::Some((x2ca, false)),
        Option::Some((y, ys)) => {
            if (crate::Bytes::text_equal(x1ca.clone(), y.clone())) {
                Option::Some((x2ca, true))
            } else {
                crate::runtime::Option::bind_borrowed(&crate::RustLight_Index::next(x2ca), {
                    let ys_cap = ys.clone();
                    let x1ca_cap = x1ca.clone();
                    Rc::new(move |j: u64| -> Option<(u64, bool)> {
                        symbol_position(x1ca_cap.clone(), j, ys_cap.clone())
                    }) as Rc<dyn Fn(u64) -> Option<(u64, bool)>>
                })
            }
        }
    }
}

pub fn intern(x0: Symtab, name: List<u8>) -> Option<(Symtab, u64)> {
    {
        let (Symtab::SymTab(names), namea) = (x0, name);
        crate::runtime::Option::map_option_borrowed(
            {
                let namea_cap = namea.clone();
                let names_cap = names.clone();
                Rc::new(move |a: (u64, bool)| -> (Symtab, u64) {
                    {
                        let (i, found) = a;
                        (
                            Symtab::SymTab(if (found) {
                                names_cap.clone()
                            } else {
                                append(
                                    names_cap.clone(),
                                    identity::<List<List<u8>>>(List::cons(
                                        namea_cap.clone(),
                                        identity::<List<List<u8>>>(List::nil()),
                                    )),
                                )
                            }),
                            i,
                        )
                    }
                }) as Rc<dyn Fn((u64, bool)) -> (Symtab, u64)>
            },
            &symbol_position(namea.clone(), 0u64, names.clone()),
        )
    }
}

pub fn spelling(x0: Symtab, i: u64) -> Option<List<u8>> {
    {
        let (Symtab::SymTab(names), ia) = (x0, i);
        crate::RustLight_Index::at(names.clone(), ia)
    }
}

pub fn sym_clone() -> u64 {
    0u64
}

pub fn lookup_symbol(x0: Symtab, name: List<u8>) -> Option<u64> {
    {
        let (Symtab::SymTab(names), namea) = (x0, name);
        match (symbol_position(namea.clone(), 0u64, names.clone())) {
            Option::None => Option::<u64>::None,
            Option::Some((i, true)) => Option::Some(i),
            Option::Some((_, false)) => Option::<u64>::None,
        }
    }
}

pub fn initial_symtab() -> Symtab {
    Symtab::SymTab(mapa(
        Rc::new(move |a: List<u8>| -> List<u8> {
            mapa(
                Rc::new(move |aa: u8| -> u8 { aa }) as Rc<dyn Fn(u8) -> u8>,
                a.clone(),
            )
        }) as Rc<dyn Fn(List<u8>) -> List<u8>>,
        identity::<List<List<u8>>>(List::cons(
            identity::<List<u8>>(crate::Bytes::List::literal(b"clone")),
            identity::<List<List<u8>>>(List::cons(
                identity::<List<u8>>(crate::Bytes::List::literal(b"Copy")),
                identity::<List<List<u8>>>(List::cons(
                    identity::<List<u8>>(crate::Bytes::List::literal(b"Box")),
                    identity::<List<List<u8>>>(List::cons(
                        identity::<List<u8>>(crate::Bytes::List::literal(b"Rc")),
                        identity::<List<List<u8>>>(List::cons(
                            identity::<List<u8>>(crate::Bytes::List::literal(b"identity")),
                            identity::<List<List<u8>>>(List::nil()),
                        )),
                    )),
                )),
            )),
        )),
    ))
}

pub fn written_path(x0: PathRef) -> List<u64> {
    crate::util::written_path_borrowed(&x0)
}

pub(crate) fn written_path_borrowed(x0: &PathRef) -> List<u64> {
    {
        let PathRef::PathRef(x1, _) = x0;
        (*x1).clone()
    }
}

pub fn equal_vis(x0: Vis, x1: Vis) -> bool {
    crate::util::equal_vis_borrowed(&x0, &x1)
}

pub(crate) fn equal_vis_borrowed(x0: &Vis, x1: &Vis) -> bool {
    match ((x0, x1)) {
        (Vis::Pub, Vis::PubCrate) => false,
        (Vis::PubCrate, Vis::Pub) => false,
        (Vis::Priv, Vis::PubCrate) => false,
        (Vis::PubCrate, Vis::Priv) => false,
        (Vis::Priv, Vis::Pub) => false,
        (Vis::Pub, Vis::Priv) => false,
        (Vis::PubCrate, Vis::PubCrate) => true,
        (Vis::Pub, Vis::Pub) => true,
        (Vis::Priv, Vis::Priv) => true,
    }
}
