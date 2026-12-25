pub mod Euclidean_Rings {
use num_bigint::*;
use num_traits::sign::Signed as _;

use crate::Arith::divide_integer;
use crate::Arith::modulo_integer;

pub fn divide_nat (m: BigInt, n: BigInt) -> BigInt {
    divide_integer(m.clone(), n.clone())
}

pub fn modulo_nat (m: BigInt, n: BigInt) -> BigInt {
    modulo_integer(m.clone(), n.clone())
}
}
pub mod String {
    use crate::Bytes::List;
    use crate::HOL::Equal;
    impl Equal for u8 {
        fn equal(native_arg: u8, native_arh: u8) -> bool {
            native_arg == native_arh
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
            (x, Set::Coset(xs)) => Set::Coset(remove_all((*x).clone(), (*xs).clone())),
            (x, Set::Set(xs)) => Set::Set(crate::List::insert((*x).clone(), (*xs).clone())),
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
            (x, Set::Coset(xs)) => !crate::List::member((*xs).clone(), (*x).clone()),
            (x, Set::Set(xs)) => crate::List::member((*xs).clone(), (*x).clone()),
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
use num_bigint::*;
use num_traits::sign::Signed as _;

use ::std::convert::identity;
use crate::Arith::One;
use crate::Arith::suc;
use crate::Bytes::List;
use crate::Fun::comp;
use crate::Fun::id;
use crate::HOL::Equal;
use crate::HOL::eq;
use crate::Product_Type::Unit;
use crate::RustLight::Option;

use std::rc::Rc;

impl <A : Clone + Equal + 'static> Equal for List<A> {
    fn equal (x1a: List<A>, x2a: List<A>) -> bool {
        match crate::Bytes::uncons(x1a.clone()) {
            Option::<(A, List<A>)>::None => match crate::Bytes::uncons(x2a.clone()) {
                Option::<(A, List<A>)>::None => true,
                Option::Some ((_, _)) => false,
                _ => panic!("non-exhaustive match")
            },
            Option::Some ((y, ys)) => match crate::Bytes::uncons(x2a.clone()) {
                Option::<(A, List<A>)>::None => false,
                Option::Some ((ya, ysa)) => eq(y.clone(), ya.clone()) &&
      <List<A> as Equal>::equal(ys.clone(), ysa.clone()),
                _ => panic!("non-exhaustive match")
            },
            _ => panic!("non-exhaustive match")
        }
    }
}

pub fn nth <A> (xaa: List<A>, x3a: BigInt) -> A
where
    A : Clone + 'static
{
    if x3a.clone() == BigInt::ZERO {
        match crate::Bytes::uncons(xaa.clone()) {
            Option::<(A, List<A>)>::None => panic!("{}", "Missing pattern in List.nth."),
            Option::Some ((y, _)) => y.clone(),
            _ => panic!("non-exhaustive match")
        }
    } else {
        match crate::Bytes::uncons(xaa.clone()) {
            Option::<(A, List<A>)>::None => panic!("{}", "Missing pattern in List.nth."),
            Option::Some ((_, ys)) => nth(ys.clone(), (match (x3a.clone().clone(), <BigInt as One>::one().clone()) { (m, n) => if m <= n { BigInt::ZERO } else { m - n } })),
            _ => panic!("non-exhaustive match")
        }
    }
}

pub fn fold <B, A> (x1ca: Rc<dyn Fn(A, B) -> B>, xaa: List<A>, x2ca: B) -> B
where
    A : Clone + 'static,
    B : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => x2ca.clone(),
        Option::Some ((y, ys)) => fold(x1ca.clone(), ys.clone(), (*x1ca)(y.clone(), x2ca.clone())),
        _ => panic!("non-exhaustive match")
    }
}

pub fn rev <A> (xs: List<A>) -> List<A>
where
    A : Clone + 'static
{
    fold(((Rc::new(move |a: A, b: List<A>| -> List<A> {
        identity::<List<A>>(List::cons(a.clone(), b.clone()))
    })) as Rc<dyn Fn(A, List<A>) -> List<A>>), xs.clone(), identity::<List<A>>(List::nil()))
}

pub fn drop <A> (x1ba: BigInt, xaa: List<A>) -> List<A>
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if x1ba.clone() == BigInt::ZERO {
            identity::<List<A>>(List::cons(y.clone(), ys.clone()))
        } else {
            drop((match (x1ba.clone().clone(), <BigInt as One>::one().clone()) { (m, n) => if m <= n { BigInt::ZERO } else { m - n } }), ys.clone())
        },
        _ => panic!("non-exhaustive match")
    }
}

pub fn find <A> (x1ba: Rc<dyn Fn(A) -> bool>, xaa: List<A>) -> Option<A>
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => Option::<A>::None,
        Option::Some ((y, ys)) => if (*x1ba)(y.clone()) {
            Option::Some (y.clone())
        } else {
            find(x1ba.clone(), ys.clone())
        },
        _ => panic!("non-exhaustive match")
    }
}

pub fn null <A> (xaa: List<A>) -> bool
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => true,
        Option::Some ((_, _)) => false,
        _ => panic!("non-exhaustive match")
    }
}

pub fn last <A> (xaa: List<A>) -> A
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => panic!("{}", "Missing pattern in List.last."),
        Option::Some ((y, ys)) => if null(ys.clone()) {
            y.clone()
        } else {
            last(ys.clone())
        },
        _ => panic!("non-exhaustive match")
    }
}

pub fn append <A> (xaa: List<A>, x3a: List<A>) -> List<A>
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => x3a.clone(),
        Option::Some ((y, ys)) => identity::<List<A>>(List::cons(y.clone(),
                append(ys.clone(), x3a.clone()))),
        _ => panic!("non-exhaustive match")
    }
}

pub fn maps <B, A> (x1ba: Rc<dyn Fn(A) -> List<B>>, xaa: List<A>) -> List<B>
where
    A : Clone + 'static,
    B : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => identity::<List<B>>(List::nil()),
        Option::Some ((y, ys)) => append((*x1ba)(y.clone()), maps(x1ba.clone(), ys.clone())),
        _ => panic!("non-exhaustive match")
    }
}

pub fn take <A> (x1ba: BigInt, xaa: List<A>) -> List<A>
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if x1ba.clone() == BigInt::ZERO {
            identity::<List<A>>(List::nil())
        } else {
            identity::<List<A>>(List::cons(y.clone(),
                                  take((match (x1ba.clone().clone(), <BigInt as One>::one().clone()) { (m, n) => if m <= n { BigInt::ZERO } else { m - n } }), ys.clone())))
        },
        _ => panic!("non-exhaustive match")
    }
}

pub fn foldl <A, B> (x1ca: Rc<dyn Fn(A, B) -> A>, x2ca: A, xaa: List<B>) -> A
where
    A : Clone + 'static,
    B : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(B, List<B>)>::None => x2ca.clone(),
        Option::Some ((y, a)) => foldl(x1ca.clone(), (*x1ca)(x2ca.clone(), y.clone()), a.clone()),
        _ => panic!("non-exhaustive match")
    }
}

pub fn foldr <B, A>
    (x1ba: Rc<dyn Fn(A, B) -> B>, xaa: List<A>) -> Rc<dyn Fn(B) -> B>
where
    A : Clone + 'static,
    B : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => ((Rc::new(move |a: B| -> B {
            id(a.clone())
        })) as Rc<dyn Fn(B) -> B>),
        Option::Some ((y, ys)) => (({
            let ys_cap = ys.clone();
            let y_cap = y.clone();
            let x1ba_cap = x1ba.clone();
            Rc::new(move |a: B| -> B {
                (*comp((({
                    let y_capa = y_cap.clone();
                    let x1ba_capa = x1ba_cap.clone();
                    Rc::new(move |b: B| -> B {
                        (*x1ba_capa)(y_capa.clone(), b.clone())
                    })
                }) as Rc<dyn Fn(B) -> B>), (({
                    let ys_capa = ys_cap.clone();
                    let x1ba_capa = x1ba_cap.clone();
                    Rc::new(move |aa: B| -> B {
                        (*foldr(x1ba_capa.clone(), ys_capa.clone()))(aa.clone())
                    })
                }) as Rc<dyn Fn(B) -> B>)))(a.clone())
            })
        }) as Rc<dyn Fn(B) -> B>),
        _ => panic!("non-exhaustive match")
    }
}

pub fn concat <A> (xss: List<List<A>>) -> List<A>
where
    A : Clone + 'static
{
    (*foldr(((Rc::new(move |a: List<A>, b: List<A>| -> List<A> {
        append(a.clone(), b.clone())
    })) as Rc<dyn Fn(List<A>,
                      List<A>) -> List<A>>), xss.clone()))(identity::<List<A>>(List::nil()))
}

pub fn filter <A> (x1ba: Rc<dyn Fn(A) -> bool>, xaa: List<A>) -> List<A>
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if (*x1ba)(y.clone()) {
            identity::<List<A>>(List::cons(y.clone(),
                                  filter(x1ba.clone(), ys.clone())))
        } else {
            filter(x1ba.clone(), ys.clone())
        },
        _ => panic!("non-exhaustive match")
    }
}

pub fn member <A> (xaa: List<A>, x3a: A) -> bool
where
    A : Clone + Equal + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => false,
        Option::Some ((y, ys)) => eq(y.clone(), x3a.clone()) ||
                                    member(ys.clone(), x3a.clone()),
        _ => panic!("non-exhaustive match")
    }
}

pub fn insert <A> (x: A, xs: List<A>) -> List<A>
where
    A : Clone + Equal + 'static
{
    if member(xs.clone(), x.clone()) {
        xs.clone()
    } else {
        identity::<List<A>>(List::cons(x.clone(), xs.clone()))
    }
}

pub fn butlast <A> (xaa: List<A>) -> List<A>
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if null(ys.clone()) {
            identity::<List<A>>(List::nil())
        } else {
            identity::<List<A>>(List::cons(y.clone(), butlast(ys.clone())))
        },
        _ => panic!("non-exhaustive match")
    }
}

pub fn hd <A> (xa: List<A>) -> A
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xa.clone()) {
        Option::<(A, List<A>)>::None => panic!("{}", "Missing pattern in List.list.hd."),
        Option::Some ((y, _)) => y.clone(),
        _ => panic!("non-exhaustive match")
    }
}

pub fn tl <A> (xa: List<A>) -> List<A>
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xa.clone()) {
        Option::<(A, List<A>)>::None => identity::<List<A>>(List::nil()),
        Option::Some ((_, ys)) => ys.clone(),
        _ => panic!("non-exhaustive match")
    }
}

pub fn list_ex <A> (x1ba: Rc<dyn Fn(A) -> bool>, xaa: List<A>) -> bool
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => false,
        Option::Some ((y, ys)) => (*x1ba)(y.clone()) ||
                                    list_ex(x1ba.clone(), ys.clone()),
        _ => panic!("non-exhaustive match")
    }
}

pub fn remdups <A> (xaa: List<A>) -> List<A>
where
    A : Clone + Equal + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if member(ys.clone(), y.clone()) {
            remdups(ys.clone())
        } else {
            identity::<List<A>>(List::cons(y.clone(), remdups(ys.clone())))
        },
        _ => panic!("non-exhaustive match")
    }
}

pub fn mapa <B, A> (x1ba: Rc<dyn Fn(A) -> B>, xa: List<A>) -> List<B>
where
    A : Clone + 'static,
    B : Clone + 'static
{
    match crate::Bytes::uncons(xa.clone()) {
        Option::<(A, List<A>)>::None => identity::<List<B>>(List::nil()),
        Option::Some ((y, ys)) => identity::<List<B>>(List::cons((*x1ba)(y.clone()),
                mapa(x1ba.clone(), ys.clone()))),
        _ => panic!("non-exhaustive match")
    }
}

pub fn drop_while <A> (x1ba: Rc<dyn Fn(A) -> bool>, xaa: List<A>) -> List<A>
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if (*x1ba)(y.clone()) {
            drop_while(x1ba.clone(), ys.clone())
        } else {
            identity::<List<A>>(List::cons(y.clone(), ys.clone()))
        },
        _ => panic!("non-exhaustive match")
    }
}

pub fn remove_all <A> (x1ba: A, xaa: List<A>) -> List<A>
where
    A : Clone + Equal + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if eq(x1ba.clone(), y.clone()) {
            remove_all(x1ba.clone(), ys.clone())
        } else {
            identity::<List<A>>(List::cons(y.clone(),
                                  remove_all(x1ba.clone(), ys.clone())))
        },
        _ => panic!("non-exhaustive match")
    }
}

pub fn replicate <A> (n: BigInt, x: A) -> List<A>
where
    A : Clone + 'static
{
    if n.clone() == BigInt::ZERO {
        identity::<List<A>>(List::nil())
    } else {
        identity::<List<A>>(List::cons(x.clone(),
                              replicate((match (n.clone().clone(), <BigInt as One>::one().clone()) { (m, n) => if m <= n { BigInt::ZERO } else { m - n } }), x.clone())))
    }
}

pub fn take_while <A> (x1ba: Rc<dyn Fn(A) -> bool>, xaa: List<A>) -> List<A>
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => identity::<List<A>>(List::nil()),
        Option::Some ((y, ys)) => if (*x1ba)(y.clone()) {
            identity::<List<A>>(List::cons(y.clone(),
                                  take_while(x1ba.clone(), ys.clone())))
        } else {
            identity::<List<A>>(List::nil())
        },
        _ => panic!("non-exhaustive match")
    }
}

pub fn gen_length <A> (xca: BigInt, xaa: List<A>) -> BigInt
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => xca.clone(),
        Option::Some ((_, a)) => gen_length(suc(xca.clone()), a.clone()),
        _ => panic!("non-exhaustive match")
    }
}

pub fn list_all <A> (x1ba: Rc<dyn Fn(A) -> bool>, xaa: List<A>) -> bool
where
    A : Clone + 'static
{
    match crate::Bytes::uncons(xaa.clone()) {
        Option::<(A, List<A>)>::None => true,
        Option::Some ((y, ys)) => (*x1ba)(y.clone()) &&
                                    list_all(x1ba.clone(), ys.clone()),
        _ => panic!("non-exhaustive match")
    }
}

pub fn size_list <A> (x: List<A>) -> BigInt
where
    A : Clone + 'static
{
    gen_length(BigInt::ZERO, x.clone())
}
}

pub mod Arith {
use num_bigint::*;
use num_traits::sign::Signed as _;

use ::std::convert::identity;
use crate::Fun::comp;
use crate::Orderings::Ord;
use crate::Orderings::max;
use crate::Product_Type::apsnd;
use crate::Product_Type::fst;
use crate::Product_Type::snd;

use std::rc::Rc;

#[derive(Clone)]
pub enum Num {
    One,
    Bit0 (Box<Num>),
    Bit1 (Box<Num>)
}

impl One for BigInt {
    fn one () -> BigInt {
        num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[1])
    }
}

pub trait One {
    fn one () -> Self where Self: Sized;
}

pub trait Times {
    fn times (x0: Self, x1: Self) -> Self where Self: Sized;
}

pub trait Power : One + Times {
    
}

impl<T : One + Times> Power for T {}

impl Times for BigInt {
    fn times (native_arg: BigInt, native_arh: BigInt) -> BigInt {
        native_arg.clone() * native_arh.clone()
    }
}

impl Ord for BigInt {
    fn less_eq (native_arg: BigInt, native_arh: BigInt) -> bool {
        native_arg.clone() <= native_arh.clone()
    }
    fn less (native_arg: BigInt, native_arh: BigInt) -> bool {
        native_arg.clone() < native_arh.clone()
    }
}

pub fn nat (k: BigInt) -> BigInt {
    max(BigInt::ZERO, k.clone())
}

pub fn suc (n: BigInt) -> BigInt {
    n.clone() + <BigInt as One>::one()
}

pub fn power <A> (a: A, n: BigInt) -> A
where
    A : Clone + Power + 'static
{
    if n.clone() == BigInt::ZERO {
        <A as One>::one()
    } else {
        <A as Times>::times(a.clone(), power(a.clone(), (match (n.clone().clone(), <BigInt as One>::one().clone()) { (m, n) => if m <= n { BigInt::ZERO } else { m - n } })))
    }
}

pub fn uminus_int (k: BigInt) -> BigInt {
    (- k.clone())
}

pub fn zero_int () -> BigInt {
    BigInt::ZERO
}

pub fn abs_int (i: BigInt) -> BigInt {
    if i.clone() < zero_int() {
        uminus_int(i.clone())
    } else {
        i.clone()
    }
}

pub fn int_of_nat (n: BigInt) -> BigInt {
    n.clone()
}

pub fn divmod_integer (k: BigInt, l: BigInt) -> (BigInt, BigInt) {
    if k.clone() == BigInt::ZERO {
        (BigInt::ZERO, BigInt::ZERO)
    } else {
        if BigInt::ZERO < l.clone() {
            if BigInt::ZERO < k.clone() {
                identity::<(BigInt, BigInt)>((match (k.clone().clone(), l.clone().clone()) { (k, l) => { let k = k.abs(); let l = l.abs(); if l == BigInt::ZERO { (BigInt::ZERO, k) } else { let q = k.clone() / l.clone(); let r = k % l; (q, r) } } }))
            } else {
                match identity::<(BigInt, BigInt)>((match (k.clone().clone(), l.clone().clone()) { (k, l) => { let k = k.abs(); let l = l.abs(); if l == BigInt::ZERO { (BigInt::ZERO, k) } else { let q = k.clone() / l.clone(); let r = k % l; (q, r) } } })) {
                    (r, s) => if s.clone() == BigInt::ZERO {
                        ((- r.clone()), BigInt::ZERO)
                    } else {
                        ((- r.clone()) -
                           num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[1]), l.clone() -
              s.clone())
                    },
                    _ => panic!("non-exhaustive match")
                }
            }
        } else {
            if l.clone() == BigInt::ZERO {
                (BigInt::ZERO, k.clone())
            } else {
                apsnd(
                    ((Rc::new(move |a: BigInt| -> BigInt {
                        (- a.clone())
                    })) as Rc<dyn Fn(BigInt) -> BigInt>),
                    if k.clone() < BigInt::ZERO {
                        identity::<(BigInt, BigInt)>((match (k.clone().clone(), l.clone().clone()) { (k, l) => { let k = k.abs(); let l = l.abs(); if l == BigInt::ZERO { (BigInt::ZERO, k) } else { let q = k.clone() / l.clone(); let r = k % l; (q, r) } } }))
                    } else {
                        match identity::<(BigInt, BigInt)>((match (k.clone().clone(), l.clone().clone()) { (k, l) => { let k = k.abs(); let l = l.abs(); if l == BigInt::ZERO { (BigInt::ZERO, k) } else { let q = k.clone() / l.clone(); let r = k % l; (q, r) } } })) {
                            (r, s) => if s.clone() == BigInt::ZERO {
                                ((- r.clone()), BigInt::ZERO)
                            } else {
                                ((- r.clone()) -
                                   num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &[1]), (- l.clone()) -
                      s.clone())
                            },
                            _ => panic!("non-exhaustive match")
                        }
                    }
                )
            }
        }
    }
}

pub fn char_of_nat (x: BigInt) -> u8 {
    (*comp(((Rc::new(move |a: BigInt| -> u8 {
        crate::Rust_Char::low_byte(a.clone())
    })) as Rc<dyn Fn(BigInt) -> u8>), ((Rc::new(move |a: BigInt| -> BigInt {
        a.clone()
    })) as Rc<dyn Fn(BigInt) -> BigInt>)))(x.clone())
}

pub fn nat_of_char (c: u8) -> BigInt {
    BigInt::from(c.clone())
}

pub fn divide_integer (k: BigInt, l: BigInt) -> BigInt {
    fst(divmod_integer(k.clone(), l.clone()))
}

pub fn modulo_integer (k: BigInt, l: BigInt) -> BigInt {
    snd(divmod_integer(k.clone(), l.clone()))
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
            Option::<((A, B), List<(A, B)>)>::None => Option::<B>::None,
            Option::Some(((x3a, x2ba), ys)) => {
                if (eq(x3a.clone(), xca.clone())) {
                    Option::Some(x2ba.clone())
                } else {
                    map_of(ys.clone(), xca.clone())
                }
            }
            _ => panic!("non-exhaustive match"),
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
            (Option::<A>::None, _) => Option::<B>::None,
            (Option::Some(x), f) => (*f)((*x).clone()),
            _ => panic!("non-exhaustive match"),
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
            Option::<A>::None => true,
            _ => panic!("non-exhaustive match"),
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
            (_, Option::<A>::None) => Option::<B>::None,
            (f, Option::Some(x2)) => Option::Some((*f)((*x2).clone())),
            _ => panic!("non-exhaustive match"),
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
    use crate::Bytes::List;
    use crate::HOL::Equal;
    use crate::HOL::eq;
    use std::rc::Rc;
    impl<A: Clone + Equal + 'static, B: Clone + Equal + 'static> Equal for (A, B) {
        fn equal(x0: (A, B), x1: (A, B)) -> bool {
            {
                let ((x1, x2), (y1, y2)) = (x0, x1);
                eq(x1.clone(), y1.clone()) && eq(x2.clone(), y2.clone())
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
            let (f, (x, y)) = (f, x1);
            ((*f)(x.clone()), y.clone())
        }
    }
    pub fn apsnd<B, C, A>(f: Rc<dyn Fn(A) -> B>, x1: (C, A)) -> (C, B)
    where
        A: Clone + 'static,
        B: Clone + 'static,
        C: Clone + 'static,
    {
        {
            let (f, (x, y)) = (f, x1);
            (x.clone(), (*f)(y.clone()))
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
            let (f, g, (a, b)) = (f, g, x2);
            ((*f)(a.clone()), (*g)(b.clone()))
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
    pub fn id<A>(x: A) -> A
    where
        A: Clone + 'static,
    {
        (*Rc::new(move |xa: A| xa.clone()))(x.clone())
    }
    pub fn comp<B, C, A>(f: Rc<dyn Fn(A) -> B>, g: Rc<dyn Fn(C) -> A>) -> Rc<dyn Fn(C) -> B>
    where
        A: Clone + 'static,
        B: Clone + 'static,
        C: Clone + 'static,
    {
        Rc::new(move |x: C| -> B { (*f)((*g)(x.clone())) })
    }
}

pub mod RustLight_Index;
pub mod Rust_Char;
pub mod Bytes;
