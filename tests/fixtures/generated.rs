use std::rc::Rc;
use std::marker::PhantomData;
use ::std::convert::identity;

#[derive(Clone)]
enum Choice<A, B> {
    First(A),
    Second(B),
}

#[derive(Clone)]
enum Mark<T> {
    Wrap(PhantomData<T>),
}

fn swap<A: Clone, B: Clone>(x: Choice<A, B>) -> Choice<B, A> {
    match x {
        Choice::<_, B>::First(a) => Choice::<B, _>::Second(a),
        Choice::<A, _>::Second(b) => Choice::<_, A>::First(b),
    }
}

fn marked<T: Clone>(x: T) -> bool {
    let Mark::Wrap(PhantomData::<T>) = Mark::Wrap(PhantomData::<T>);
    match swap(Choice::<T, bool>::First(x)) {
        Choice::First(_) => false,
        Choice::Second(_) => true,
    }
}

pub fn witnesses() -> bool {
    marked(identity::<bool>(false))
}

pub fn shared() -> bool {
    fn adapt<A: Clone + 'static>(f: Rc<dyn Fn(bool, A) -> A>) -> Rc<dyn Fn(bool) -> Rc<dyn Fn(A) -> A>> {
        Rc::new(move |a: bool| {
            let g = f.clone();
            Rc::new(move |b: A| g(a, b.clone())) as Rc<dyn Fn(A) -> A>
        })
    }
    let f = adapt::<bool>(Rc::new(move |a: bool, b: bool| a && !b));
    let g = f(true);
    let h = g.clone();
    g(false) && !h(true) && !f(false)(false)
}

pub fn reborrow() -> bool {
    fn flip(p: &mut bool) { *p = !*p; }
    fn read(p: &bool) -> bool { *p }
    let mut x = false;
    let p = &mut x;
    flip(p);
    let a = read(p);
    flip(p);
    a && !*p
}

trait Flag {
    fn get(x: Self) -> bool where Self: Sized;
}

impl Flag for bool {
    fn get(x: bool) -> bool { !x }
}

pub fn nested() -> bool {
    fn apply<T: Flag>(x: T) -> bool { sibling(x) }
    fn sibling<T: Flag>(x: T) -> bool { <T as Flag>::get(x) }
    apply(false)
}

pub fn retained() -> (Rc<dyn Fn(bool) -> bool>, Rc<dyn Fn(bool) -> bool>) {
    let f = Rc::new(move |x: bool| !x) as Rc<dyn Fn(bool) -> bool>;
    let g = f.clone();
    let h = Rc::new(move |x: bool| g(x)) as Rc<dyn Fn(bool) -> bool>;
    (f, h)
}

pub fn direct() -> Rc<dyn Fn(bool) -> bool> {
    let f = Rc::new(move |x: bool| !x) as Rc<dyn Fn(bool) -> bool>;
    Rc::new(move |x: bool| f(x)) as Rc<dyn Fn(bool) -> bool>
}
