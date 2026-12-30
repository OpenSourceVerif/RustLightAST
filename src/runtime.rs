pub mod String {
    use crate::HOL::Equal;
    impl Equal for u8 {
        fn equal(x: u8, y: u8) -> bool {
            x == y
        }
    }
}

pub mod Set {
    use ::std::convert::identity;
    use crate::Bytes::List;
    use crate::HOL::Equal;
    use crate::List::remove_all;
    #[derive(Clone)]
    pub enum Set<A> {
        Set(List<A>),
        Coset(List<A>),
    }
    pub fn insert<A>(x: A, xa1: Set<A>) -> Set<A>
    where
        A: Clone + Equal + 'static,
    {
        crate::runtime::Set::insert_borrowed::<A>(&x, &xa1)
    }
    pub(crate) fn insert_borrowed<A>(x: &A, xa1: &Set<A>) -> Set<A>
    where
        A: Clone + Equal + 'static,
    {
        match ((x, xa1)) {
            (xa, Set::Coset(xs)) => Set::Coset(remove_all((*xa).clone(), (*xs).clone())),
            (xa, Set::Set(xs)) => Set::Set(crate::List::insert((*xa).clone(), (*xs).clone())),
        }
    }
    pub fn member<A>(x: A, xa1: Set<A>) -> bool
    where
        A: Clone + Equal + 'static,
    {
        crate::runtime::Set::member_borrowed::<A>(&x, &xa1)
    }
    pub(crate) fn member_borrowed<A>(x: &A, xa1: &Set<A>) -> bool
    where
        A: Clone + Equal + 'static,
    {
        match ((x, xa1)) {
            (xa, Set::Coset(xs)) => !crate::List::member((*xs).clone(), (*xa).clone()),
            (xa, Set::Set(xs)) => crate::List::member((*xs).clone(), (*xa).clone()),
        }
    }
    pub fn bot_set<A>() -> Set<A>
    where
        A: Clone + 'static,
    {
        Set::Set(identity::<List<A>>(List::nil()))
    }
}


pub mod List {
use ::std::convert::identity;
use crate::Arith::suc;
use crate::Bytes::List;
use crate::Fun::comp;
use crate::Fun::id;
use crate::HOL::Equal;
use crate::HOL::eq;
use crate::RustLight::Option;
use std::rc::Rc;
impl<A: Clone + Equal + 'static> Equal for List<A> {
    fn equal (x1a: List<A>, x2a: List<A>) -> bool {
        match crate::Bytes::uncons(x1a.clone()) {
            Option::None => match crate::Bytes::uncons(x2a.clone()) {
                Option::None => true,
                Option::Some ((_, _)) => false,
                _ => panic!("non-exhaustive match"),
            },
            Option::Some ((y, ys)) => match crate::Bytes::uncons(x2a.clone()) {
                Option::None => false,
                Option::Some ((ya, ysa)) => crate::HOL::eq(y.clone(), ya.clone()) && <crate::Bytes::List<A> as crate::HOL::Equal>::equal(ys.clone(), ysa.clone()),
                _ => panic!("non-exhaustive match"),
            },
            _ => panic!("non-exhaustive match"),
        }
    }
}
pub fn nth<A> (xaa: List<A>, x3a: num_bigint::BigInt) -> A where A: Clone + 'static {
    if x3a.clone() == num_bigint::BigInt::ZERO {
        match crate::Bytes::uncons(xaa.clone()) {
            Option::None => panic!("{}", "Missing pattern in List.nth."),
            Option::Some ((y, _)) => y.clone(),
            _ => panic!("non-exhaustive match"),
        }
    } else {
        match crate::Bytes::uncons(xaa.clone()) {
            Option::None => panic!("{}", "Missing pattern in List.nth."),
            Option::Some ((_, ys)) => nth(ys.clone(), crate::Rust_Numbers::subtract(x3a.clone(), num_bigint::BigInt::from(1u8))),
            _ => panic!("non-exhaustive match"),
        }
    }
}
pub fn fold<B, A> (x1ca: Rc<dyn Fn(A, B) -> B>, xaa: List<A>, x2ca: B) -> B where A: Clone + 'static, B: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => x2ca.clone(),
        Option::Some ((y, ys)) => fold(x1ca.clone(), ys.clone(), (*x1ca)(y.clone(), x2ca.clone())),
        _ => panic!("non-exhaustive match"),
    }
}
pub fn rev<A> (xs: List<A>) -> List<A> where A: Clone + 'static {
    fold(
        Rc::new(move |a: A, b: List<A>| -> List<A> {
            identity::<List<A>>(List::cons(a.clone(), b.clone()))
        }) as Rc<dyn Fn(A, List<A>) -> List<A>>,
        xs.clone(),
        identity::<List<A>>(List::nil())
    )
}
pub fn drop<A> (x1ba: num_bigint::BigInt, xaa: List<A>) -> List<A> where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if x1ba.clone() == num_bigint::BigInt::ZERO {
            identity::<List<A>>(List::cons(y.clone(), ys.clone()))
        } else {
            drop(crate::Rust_Numbers::subtract(x1ba.clone(), num_bigint::BigInt::from(1u8)), ys.clone())
        },
        _ => panic!("non-exhaustive match"),
    }
}
pub fn find<A> (x1ba: Rc<dyn Fn(A) -> bool>, xaa: List<A>) -> Option<A> where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => Option::<A>::None,
        Option::Some ((y, ys)) => if (*x1ba)(y.clone()) {
            Option::Some (y.clone())
        } else {
            find(x1ba.clone(), ys.clone())
        },
        _ => panic!("non-exhaustive match"),
    }
}
pub fn null<A> (xaa: List<A>) -> bool where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => true,
        Option::Some ((_, _)) => false,
        _ => panic!("non-exhaustive match"),
    }
}
pub fn last<A> (xaa: List<A>) -> A where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => panic!("{}", "Missing pattern in List.last."),
        Option::Some ((y, ys)) => if null(ys.clone()) {
            y.clone()
        } else {
            last(ys.clone())
        },
        _ => panic!("non-exhaustive match"),
    }
}
pub fn append<A> (xaa: List<A>, x3a: List<A>) -> List<A> where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => x3a.clone(),
        Option::Some ((y, ys)) => identity::<List<A>>(List::cons(y.clone(), append(ys.clone(), x3a.clone()))),
        _ => panic!("non-exhaustive match"),
    }
}
pub fn maps<B, A> (x1ba: Rc<dyn Fn(A) -> List<B>>, xaa: List<A>) -> List<B> where A: Clone + 'static, B: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => identity::<List<B>>(List::nil()),
        Option::Some ((y, ys)) => append((*x1ba)(y.clone()), maps(x1ba.clone(), ys.clone())),
        _ => panic!("non-exhaustive match"),
    }
}
pub fn take<A> (x1ba: num_bigint::BigInt, xaa: List<A>) -> List<A> where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if x1ba.clone() == num_bigint::BigInt::ZERO {
            identity::<List<A>>(List::nil())
        } else {
            identity::<List<A>>(List::cons(y.clone(), take(crate::Rust_Numbers::subtract(x1ba.clone(), num_bigint::BigInt::from(1u8)), ys.clone())))
        },
        _ => panic!("non-exhaustive match"),
    }
}
pub fn foldl<A, B> (x1ca: Rc<dyn Fn(A, B) -> A>, x2ca: A, xaa: List<B>) -> A where A: Clone + 'static, B: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => x2ca.clone(),
        Option::Some ((y, a)) => foldl(x1ca.clone(), (*x1ca)(x2ca.clone(), y.clone()), a.clone()),
        _ => panic!("non-exhaustive match"),
    }
}
pub fn foldr<B, A> (x1ba: Rc<dyn Fn(A, B) -> B>, xaa: List<A>) -> Rc<dyn Fn(B) -> B> where A: Clone + 'static, B: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => Rc::new(move |a: B| -> B {
            id(a.clone())
        }) as Rc<dyn Fn(B) -> B>,
        Option::Some ((y, ys)) => {
            let ys_cap = ys.clone();
            let y_cap = y.clone();
            let x1ba_cap = x1ba.clone();
            Rc::new(move |a: B| -> B {
                (*comp(
                    {
                        let y_cap_cap = y_cap.clone();
                        let x1ba_cap_cap = x1ba_cap.clone();
                        Rc::new(move |aa: B| -> B {
                            (*x1ba_cap_cap)(y_cap_cap.clone(), aa.clone())
                        }) as Rc<dyn Fn(B) -> B>
                    },
                    {
                        let ys_cap_cap = ys_cap.clone();
                        let x1ba_cap_cap = x1ba_cap.clone();
                        Rc::new(move |aa: B| -> B {
                            (*foldr(x1ba_cap_cap.clone(), ys_cap_cap.clone()))(aa.clone())
                        }) as Rc<dyn Fn(B) -> B>
                    }
                ))(a.clone())
            }) as Rc<dyn Fn(B) -> B>
        },
        _ => panic!("non-exhaustive match"),
    }
}
pub fn concat<A> (xss: List<List<A>>) -> List<A> where A: Clone + 'static {
    (*foldr(
        Rc::new(move |a: List<A>, b: List<A>| -> List<A> {
            append(a.clone(), b.clone())
        }) as Rc<dyn Fn(List<A>, List<A>) -> List<A>>,
        xss.clone()
    ))(identity::<List<A>>(List::nil()))
}
pub fn filter<A> (x1ba: Rc<dyn Fn(A) -> bool>, xaa: List<A>) -> List<A> where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if (*x1ba)(y.clone()) {
            identity::<List<A>>(List::cons(y.clone(), filter(x1ba.clone(), ys.clone())))
        } else {
            filter(x1ba.clone(), ys.clone())
        },
        _ => panic!("non-exhaustive match"),
    }
}
pub fn member<A> (xaa: List<A>, x3a: A) -> bool where A: Clone + Equal + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => false,
        Option::Some ((y, ys)) => crate::HOL::eq(y.clone(), x3a.clone()) || member(ys.clone(), x3a.clone()),
        _ => panic!("non-exhaustive match"),
    }
}
pub fn insert<A> (x: A, xs: List<A>) -> List<A> where A: Clone + Equal + 'static {
    if member(xs.clone(), x.clone()) {
        xs.clone()
    } else {
        identity::<List<A>>(List::cons(x.clone(), xs.clone()))
    }
}
pub fn butlast<A> (xaa: List<A>) -> List<A> where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if null(ys.clone()) {
            identity::<List<A>>(List::nil())
        } else {
            identity::<List<A>>(List::cons(y.clone(), butlast(ys.clone())))
        },
        _ => panic!("non-exhaustive match"),
    }
}
pub fn hd<A> (xa: List<A>) -> A where A: Clone + 'static {
    match crate::Bytes::uncons(xa.clone()) {
        Option::None => panic!("{}", "Missing pattern in List.list.hd."),
        Option::Some ((y, _)) => y.clone(),
        _ => panic!("non-exhaustive match"),
    }
}
pub fn tl<A> (xa: List<A>) -> List<A> where A: Clone + 'static {
    match crate::Bytes::uncons(xa.clone()) {
        Option::None => identity::<List<A>>(List::nil()),
        Option::Some ((_, ys)) => ys.clone(),
        _ => panic!("non-exhaustive match"),
    }
}
pub fn list_ex<A> (x1ba: Rc<dyn Fn(A) -> bool>, xaa: List<A>) -> bool where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => false,
        Option::Some ((y, ys)) => (*x1ba)(y.clone()) || list_ex(x1ba.clone(), ys.clone()),
        _ => panic!("non-exhaustive match"),
    }
}
pub fn remdups<A> (xaa: List<A>) -> List<A> where A: Clone + Equal + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if member(ys.clone(), y.clone()) {
            remdups(ys.clone())
        } else {
            identity::<List<A>>(List::cons(y.clone(), remdups(ys.clone())))
        },
        _ => panic!("non-exhaustive match"),
    }
}
pub fn mapa<B, A> (x1ba: Rc<dyn Fn(A) -> B>, xa: List<A>) -> List<B> where A: Clone + 'static, B: Clone + 'static {
    match crate::Bytes::uncons(xa.clone()) {
        Option::None => identity::<List<B>>(List::nil()),
        Option::Some ((y, ys)) => identity::<List<B>>(List::cons((*x1ba)(y.clone()), mapa(x1ba.clone(), ys.clone()))),
        _ => panic!("non-exhaustive match"),
    }
}
pub fn drop_while<A> (x1ba: Rc<dyn Fn(A) -> bool>, xaa: List<A>) -> List<A> where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if (*x1ba)(y.clone()) {
            drop_while(x1ba.clone(), ys.clone())
        } else {
            identity::<List<A>>(List::cons(y.clone(), ys.clone()))
        },
        _ => panic!("non-exhaustive match"),
    }
}
pub fn remove_all<A> (x1ba: A, xaa: List<A>) -> List<A> where A: Clone + Equal + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if eq(x1ba.clone(), y.clone()) {
            remove_all(x1ba.clone(), ys.clone())
        } else {
            identity::<List<A>>(List::cons(y.clone(), remove_all(x1ba.clone(), ys.clone())))
        },
        _ => panic!("non-exhaustive match"),
    }
}
pub fn replicate<A> (n: num_bigint::BigInt, x: A) -> List<A> where A: Clone + 'static {
    if n.clone() == num_bigint::BigInt::ZERO {
        identity::<List<A>>(List::nil())
    } else {
        identity::<List<A>>(List::cons(x.clone(), replicate(crate::Rust_Numbers::subtract(n.clone(), num_bigint::BigInt::from(1u8)), x.clone())))
    }
}
pub fn take_while<A> (x1ba: Rc<dyn Fn(A) -> bool>, xaa: List<A>) -> List<A> where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if (*x1ba)(y.clone()) {
            identity::<List<A>>(List::cons(y.clone(), take_while(x1ba.clone(), ys.clone())))
        } else {
            identity::<List<A>>(List::nil())
        },
        _ => panic!("non-exhaustive match"),
    }
}
pub fn gen_length<A> (xca: num_bigint::BigInt, xaa: List<A>) -> num_bigint::BigInt where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => xca.clone(),
        Option::Some ((_, a)) => gen_length(suc(xca.clone()), a.clone()),
        _ => panic!("non-exhaustive match"),
    }
}
pub fn list_all<A> (x1ba: Rc<dyn Fn(A) -> bool>, xaa: List<A>) -> bool where A: Clone + 'static {
    match crate::Bytes::uncons(xaa.clone()) {
        Option::None => true,
        Option::Some ((y, ys)) => (*x1ba)(y.clone()) && list_all(x1ba.clone(), ys.clone()),
        _ => panic!("non-exhaustive match"),
    }
}
pub fn size_list<A> (z: List<A>) -> num_bigint::BigInt where A: Clone + 'static {
    gen_length(num_bigint::BigInt::ZERO, z.clone())
}
}
pub mod Arith {
    use crate::Fun::comp;
    use crate::Orderings::Ord;
    use std::rc::Rc;
    pub trait One {
        fn one() -> Self
        where
            Self: Sized;
    }
    impl One for num_bigint::BigInt {
        fn one() -> num_bigint::BigInt {
            num_bigint::BigInt::from(1u8)
        }
    }
    pub trait Times {
        fn times(x0: Self, x1: Self) -> Self
        where
            Self: Sized;
    }
    pub trait Power: One + Times {}
    impl Times for num_bigint::BigInt {
        fn times(x: num_bigint::BigInt, y: num_bigint::BigInt) -> num_bigint::BigInt {
            x.clone() * y.clone()
        }
    }
    impl Power for num_bigint::BigInt {}
    impl Ord for num_bigint::BigInt {
        fn less_eq(x: num_bigint::BigInt, y: num_bigint::BigInt) -> bool {
            x.clone() <= y.clone()
        }
        fn less(x: num_bigint::BigInt, y: num_bigint::BigInt) -> bool {
            x.clone() < y.clone()
        }
    }
    #[derive(Clone)]
    pub enum Num {
        One,
        Bit0(Box<Num>),
        Bit1(Box<Num>),
    }
    pub fn nat(k: num_bigint::BigInt) -> num_bigint::BigInt {
        crate::Rust_Numbers::natural(crate::Orderings::max(num_bigint::BigInt::ZERO, k.clone()))
    }
    pub fn suc(n: num_bigint::BigInt) -> num_bigint::BigInt {
        n.clone() + num_bigint::BigInt::from(1u8)
    }
    pub fn power<A>(a: A, n: num_bigint::BigInt) -> A
    where
        A: Clone + Power + 'static,
    {
        if (n.clone() == num_bigint::BigInt::ZERO) {
            <A as One>::one()
        } else {
            <A as Times>::times(
                a.clone(),
                power(
                    a.clone(),
                    crate::Rust_Numbers::subtract(n.clone(), num_bigint::BigInt::from(1u8)),
                ),
            )
        }
    }
    pub fn uminus_int(k: num_bigint::BigInt) -> num_bigint::BigInt {
        -k.clone()
    }
    pub fn zero_int() -> num_bigint::BigInt {
        num_bigint::BigInt::ZERO
    }
    pub fn less_int(k: num_bigint::BigInt, l: num_bigint::BigInt) -> bool {
        k.clone() < l.clone()
    }
    pub fn abs_int(i: num_bigint::BigInt) -> num_bigint::BigInt {
        if (less_int(i.clone(), zero_int())) {
            uminus_int(i.clone())
        } else {
            i.clone()
        }
    }
    pub fn int_of_nat(n: num_bigint::BigInt) -> num_bigint::BigInt {
        n.clone()
    }
    pub fn char_of_nat(z: num_bigint::BigInt) -> u8 {
        (*comp(
            Rc::new(move |a: num_bigint::BigInt| -> u8 { crate::Rust_Char::low_byte(a.clone()) })
                as Rc<dyn Fn(num_bigint::BigInt) -> u8>,
            Rc::new(move |a: num_bigint::BigInt| -> num_bigint::BigInt { a.clone() })
                as Rc<dyn Fn(num_bigint::BigInt) -> num_bigint::BigInt>,
        ))(z.clone())
    }
    pub fn nat_of_char(c: u8) -> num_bigint::BigInt {
        crate::Rust_Numbers::natural(num_bigint::BigInt::from(c))
    }
}

pub mod Orderings {
    pub trait Ord {
        fn less_eq(x0: Self, x1: Self) -> bool
        where
            Self: Sized;
        fn less(x0: Self, x1: Self) -> bool
        where
            Self: Sized;
    }
    pub fn max<A>(a: A, b: A) -> A
    where
        A: Clone + Ord + 'static,
    {
        if (<A as Ord>::less_eq(a.clone(), b.clone())) {
            b.clone()
        } else {
            a.clone()
        }
    }
}

pub mod Map {
    use crate::Bytes::List;
    use crate::HOL::Equal;
    use crate::HOL::eq;
    use crate::RustLight::Option;
    pub fn map_of<B, A>(xa: List<(A, B)>, xca: A) -> Option<B>
    where
        A: Clone + Equal + 'static,
        B: Clone + 'static,
    {
        match (crate::Bytes::uncons(xa.clone())) {
            Option::None => Option::<B>::None,
            Option::Some(((x3a, x2ba), ys)) => {
                if (eq(x3a.clone(), xca.clone())) {
                    Option::Some(x2ba.clone())
                } else {
                    map_of(ys.clone(), xca.clone())
                }
            }
        }
    }
}

pub mod Option {
    use crate::RustLight::Option;
    use std::rc::Rc;
    pub fn bind<B, A>(x0: Option<A>, f: Rc<dyn Fn(A) -> Option<B>>) -> Option<B>
    where
        A: Clone + 'static,
        B: Clone + 'static,
    {
        crate::runtime::Option::bind_borrowed::<B, A>(&x0, f)
    }
    pub(crate) fn bind_borrowed<B, A>(x0: &Option<A>, f: Rc<dyn Fn(A) -> Option<B>>) -> Option<B>
    where
        A: Clone + 'static,
        B: Clone + 'static,
    {
        match ((x0, f)) {
            (Option::None, _) => Option::<B>::None,
            (Option::Some(x), fa) => (*fa)((*x).clone()),
        }
    }
    pub fn is_none<A>(x0: Option<A>) -> bool
    where
        A: Clone + 'static,
    {
        crate::runtime::Option::is_none_borrowed::<A>(&x0)
    }
    pub(crate) fn is_none_borrowed<A>(x0: &Option<A>) -> bool
    where
        A: Clone + 'static,
    {
        match (x0) {
            Option::Some(_) => false,
            Option::None => true,
        }
    }
    pub fn map_option<B, A>(f: Rc<dyn Fn(A) -> B>, x1: Option<A>) -> Option<B>
    where
        A: Clone + 'static,
        B: Clone + 'static,
    {
        crate::runtime::Option::map_option_borrowed::<B, A>(f, &x1)
    }
    pub(crate) fn map_option_borrowed<B, A>(f: Rc<dyn Fn(A) -> B>, x1: &Option<A>) -> Option<B>
    where
        A: Clone + 'static,
        B: Clone + 'static,
    {
        match ((f, x1)) {
            (_, Option::None) => Option::<B>::None,
            (fa, Option::Some(x2)) => Option::Some((*fa)((*x2).clone())),
        }
    }
}

pub mod RustLight {
    #[derive(Clone)]
    pub enum Option<A> {
        None,
        Some(A),
    }
}

pub mod Product_Type {
    use crate::HOL::Equal;
    use std::rc::Rc;
    impl<A: Clone + Equal + 'static, B: Clone + Equal + 'static> Equal for (A, B) {
        fn equal(x0: (A, B), x1: (A, B)) -> bool {
            {
                let ((x1a, x2), (y1, y2)) = (x0, x1);
                crate::HOL::eq(x1a.clone(), y1.clone()) && crate::HOL::eq(x2.clone(), y2.clone())
            }
        }
    }
    #[derive(Clone)]
    pub enum Unit {
        Unity,
    }
    pub fn apfst<C, B, A>(f: Rc<dyn Fn(A) -> B>, x1: (A, C)) -> (B, C)
    where
        A: Clone + 'static,
        B: Clone + 'static,
        C: Clone + 'static,
    {
        {
            let (fa, (x, y)) = (f, x1);
            ((*fa)(x.clone()), y.clone())
        }
    }
    pub fn apsnd<B, C, A>(f: Rc<dyn Fn(A) -> B>, x1: (C, A)) -> (C, B)
    where
        A: Clone + 'static,
        B: Clone + 'static,
        C: Clone + 'static,
    {
        {
            let (fa, (x, y)) = (f, x1);
            (x.clone(), (*fa)(y.clone()))
        }
    }
    pub fn map_prod<D, B, C, A>(f: Rc<dyn Fn(A) -> B>, g: Rc<dyn Fn(C) -> D>, x2: (A, C)) -> (B, D)
    where
        A: Clone + 'static,
        B: Clone + 'static,
        C: Clone + 'static,
        D: Clone + 'static,
    {
        {
            let (fa, ga, (a, b)) = (f, g, x2);
            ((*fa)(a.clone()), (*ga)(b.clone()))
        }
    }
    pub fn fst<A, B>(x0: (A, B)) -> A
    where
        A: Clone + 'static,
        B: Clone + 'static,
    {
        crate::runtime::Product_Type::fst_borrowed::<A, B>(&x0)
    }
    pub(crate) fn fst_borrowed<A, B>(x0: &(A, B)) -> A
    where
        A: Clone + 'static,
        B: Clone + 'static,
    {
        {
            let (x1, _) = x0;
            (*x1).clone()
        }
    }
    pub fn snd<B, A>(x0: (A, B)) -> B
    where
        A: Clone + 'static,
        B: Clone + 'static,
    {
        crate::runtime::Product_Type::snd_borrowed::<B, A>(&x0)
    }
    pub(crate) fn snd_borrowed<B, A>(x0: &(A, B)) -> B
    where
        A: Clone + 'static,
        B: Clone + 'static,
    {
        {
            let (_, x2) = x0;
            (*x2).clone()
        }
    }
}

pub mod HOL {
    pub trait Equal {
        fn equal(x0: Self, x1: Self) -> bool
        where
            Self: Sized;
    }
    pub fn eq<A>(a: A, b: A) -> bool
    where
        A: Clone + Equal + 'static,
    {
        <A as Equal>::equal(a.clone(), b.clone())
    }
}

pub mod Fun {
    use std::rc::Rc;
    pub fn id<A>(z: A) -> A
    where
        A: Clone + 'static,
    {
        (*Rc::new(move |x: A| x.clone()))(z.clone())
    }
    pub fn comp<B, C, A>(f: Rc<dyn Fn(A) -> B>, g: Rc<dyn Fn(C) -> A>) -> Rc<dyn Fn(C) -> B>
    where
        A: Clone + 'static,
        B: Clone + 'static,
        C: Clone + 'static,
    {
        { Rc::new(move |x: C| -> B { (*f)((*g)(x.clone())) }) as Rc<dyn Fn(C) -> B> }
    }
}

pub mod RustLight_Index;
pub mod Rust_Numbers;
pub mod Rust_Char;
pub mod Bytes;
