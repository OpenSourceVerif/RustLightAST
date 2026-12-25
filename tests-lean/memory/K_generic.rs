// K. generic functions, whose bodies know only the bounds of their parameters

use std::cell::Cell;
use std::marker::PhantomData;

trait Base {
    fn base(&self) -> i32;
    fn more(&self) -> i32 {
        self.base() + 1
    }
}

trait Sub: Base {
    fn sub(&self) -> i32 {
        self.base() * 10 + self.more()
    }
    fn change(&mut self, x: i32);
}

struct A(i32);

impl Base for A {
    fn base(&self) -> i32 {
        self.0
    }
}

impl Sub for A {
    fn change(&mut self, x: i32) {
        self.0 = x;
    }
}

impl Base for i32 {
    fn base(&self) -> i32 {
        *self
    }
    fn more(&self) -> i32 {
        *self + 5
    }
}

impl<T: Base> Base for Option<T> {
    fn base(&self) -> i32 {
        match self {
            Some(x) => x.base(),
            None => 0,
        }
    }
}

impl<T: Base> Base for &T {
    fn base(&self) -> i32 {
        (**self).base() + 100
    }
}

impl<T: Base, U: Base> Base for (T, U) {
    fn base(&self) -> i32 {
        self.0.base() * 10 + self.1.more()
    }
}

fn supertrait<T: Sub>(x: &mut T) -> i32 {
    x.change(3);
    x.sub() + x.base()
}

pub fn case_supertraits() -> i32 {
    supertrait(&mut A(7))
}

fn predicate<T>(x: T) -> i32
where
    Option<T>: Base,
{
    Some(x).base()
}

pub fn case_implementations() -> i32 {
    let x = 4;
    predicate(5) * 10000 + predicate(&x) * 10 + (A(1), Some(2)).base()
}

fn by_reference<T: Base>(x: T) -> i32 {
    x.base()
}

fn again<T: Base>(x: &T) -> i32 {
    by_reference(x) * 1000 + x.base()
}

pub fn case_reference_as_argument() -> i32 {
    let x = 4;
    let r = &x;
    by_reference(r) * 1000000 + again(&x)
}

fn twice<T: Clone>(x: &T) -> (T, T) {
    (x.clone(), x.clone())
}

fn first<T: Copy>(v: &[T], n: usize) -> T {
    let x = v[n];
    let _y = x;
    x
}

struct Count<'a>(&'a Cell<i32>);

impl Clone for Count<'_> {
    fn clone(&self) -> Self {
        self.0.set(self.0.get() + 1);
        Count(self.0)
    }
}

pub fn case_clone_of_a_parameter() -> i32 {
    let n = Cell::new(0);
    let c = Count(&n);
    let (_a, _b) = twice(&c);
    let r = &c;
    let (_d, _e): (&Count, &Count) = twice(&r);
    let v = vec![Count(&n); 3];
    let (x, y) = twice(&Box::new(6));
    n.get() * 100 + *x * 10 + *y - v.len() as i32 + first(&[1, 2, 3], 1)
}

fn exchange<T>(a: &mut T, b: &mut T) {
    unsafe {
        let x = std::ptr::read(a);
        std::ptr::copy_nonoverlapping(b, a, 1);
        std::ptr::write(b, x);
    }
}

pub fn case_exchange_of_references() -> i32 {
    let mut x = 1;
    let mut y = 2;
    let mut a = &mut x;
    let mut b = &mut y;
    exchange(&mut a, &mut b);
    *a += 10;
    *b += 20;
    let mut p = (Box::new(1), true);
    let mut q = (Box::new(2), false);
    exchange(&mut p, &mut q);
    x * 1000 + y * 10 + *p.0
}

struct Stack<T> {
    items: Vec<T>,
    kind: PhantomData<T>,
}

impl<T> Stack<T> {
    fn new() -> Self {
        Stack { items: Vec::new(), kind: PhantomData }
    }
    fn with(mut self, x: T) -> Self {
        self.items.push(x);
        self
    }
    fn top(&self) -> Option<&T> {
        self.items.last()
    }
    fn map<U>(mut self, f: &dyn Fn(T) -> U) -> Stack<U> {
        let mut out = Stack::new();
        while let Some(x) = self.items.pop() {
            out.items.insert(0, f(x));
        }
        out
    }
}

impl<T: Base> Stack<T> {
    fn sum(&self) -> i32 {
        let mut n = 0;
        for i in 0..self.items.len() {
            n += self.items[i].base();
        }
        n
    }
}

impl<T> Drop for Stack<T> {
    fn drop(&mut self) {
        self.items.clear();
    }
}

fn wrapped() -> i32 {
    let mut v: Vec<i32> = Vec::new();
    v.push(v.len() as i32);
    v.push(v.len() as i32);
    v[1] + v.len() as i32
}

pub fn case_container() -> i32 {
    let s = Stack::new().with(1).with(2);
    let t = s.map(&|x| A(x * 2));
    t.top().unwrap().base() * 100 + t.sum() * 10 + wrapped()
}

trait Visit {
    fn visit<T: Base>(&mut self, x: T) -> &mut Self
    where
        Self: Sized;
}

struct Total {
    n: i32,
}

impl Visit for Total {
    fn visit<T: Base>(&mut self, x: T) -> &mut Self {
        self.n = self.n * 10 + x.base();
        self
    }
}

pub fn case_generic_method() -> i32 {
    let mut t = Total { n: 0 };
    t.visit(1).visit(A(2)).visit::<Option<i32>>(None);
    t.n
}

trait Zero {
    fn zero() -> Self;
    fn is(&self) -> bool;
}

impl Zero for u8 {
    fn zero() -> Self {
        0
    }
    fn is(&self) -> bool {
        *self == Self::zero()
    }
}

impl<T: Zero> Zero for Box<T> {
    fn zero() -> Self {
        Box::new(T::zero())
    }
    fn is(&self) -> bool {
        (**self).is() && <T as Zero>::zero().is()
    }
}

fn starts<T: Zero>() -> bool {
    let x: T = T::zero();
    x.is() && Zero::is(&x)
}

pub fn case_static_methods() -> bool {
    starts::<u8>() && starts::<Box<Box<u8>>>()
}
