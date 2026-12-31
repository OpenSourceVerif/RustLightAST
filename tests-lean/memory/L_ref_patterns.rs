// L. `ref` and `ref mut` in patterns

use std::cell::{Cell, RefCell};
use std::ops::{Deref, DerefMut};
use std::rc::Rc;

pub fn case_match() -> u32 {
    let v = Some(Box::new(3));
    let n = match v {
        Some(ref x) if **x > 5 => 0,
        Some(ref x) => **x,
        None => 1,
    };
    n + *v.unwrap()
}

pub fn case_match_mut() -> u32 {
    let mut v = Some(Box::new(3));
    match v {
        Some(ref mut x) => **x += 1,
        None => {}
    }
    *v.unwrap()
}

pub fn case_let() -> u32 {
    let mut a = 5;
    let ref mut b = a;
    *b += 1;
    let ref c: u32 = a;
    *c * 10 + a
}

pub fn case_let_moves_the_rest() -> u32 {
    let p = (Box::new(1), Box::new(2));
    let (ref a, b) = p;
    **a * 10 + *b
}

struct S {
    a: u32,
    b: Box<u32>,
    c: u32,
}

pub fn case_fields() -> u32 {
    let mut s = S { a: 1, b: Box::new(2), c: 3 };
    {
        let S { ref a, ref mut b, mut c } = s;
        **b += *a;
        c += 1;
        s.a = c;
    }
    s.a * 100 + *s.b * 10 + s.c
}

pub fn case_alternatives() -> u32 {
    let f = |v: (u32, u32)| match v {
        (ref a, 1) | (1, ref a) => *a,
        _ => 9,
    };
    f((5, 1)) * 100 + f((1, 6)) * 10 + f((2, 2))
}

pub fn case_below_explicit_reference() -> u32 {
    let mut v = (1, Some(5));
    match &mut v {
        &mut (ref mut a, Some(ref b)) => *a += *b,
        &mut (_, None) => {}
    }
    v.0
}

pub fn case_parameters() -> u32 {
    fn f(ref x: Box<u32>, (ref a, ref mut b): (u32, u32)) -> u32 {
        *b += 1;
        **x + *a + *b
    }
    let g = |ref x: Box<u32>| **x + 1;
    f(Box::new(3), (1, 2)) * 10 + g(Box::new(3))
}

pub fn case_if_let_while_let() -> u32 {
    let mut v = Some((3, Box::new(1)));
    let mut n = 0;
    while let Some((ref mut x, _)) = v {
        if *x == 0 {
            v = None;
        } else {
            *x -= 1;
            n += 1;
        }
    }
    let w = Some((1, Box::new(3)));
    if let Some((ref a, ref b)) = w && *a == 1 { n * 10 + **b } else { 0 }
}

pub fn case_slices() -> u32 {
    let mut v = [Box::new(1), Box::new(2), Box::new(3)];
    {
        let [ref a, .., ref mut z] = v;
        **z += **a;
    }
    let mut w = vec![1, 2, 3];
    if let [ref mut a, .., ref b] = w[..] {
        *a += *b;
    }
    *v[2] * 10 + w[0]
}

struct Counted(Cell<u32>, (u32, u32));

impl Deref for Counted {
    type Target = (u32, u32);
    fn deref(&self) -> &(u32, u32) {
        self.0.set(self.0.get() + 1);
        &self.1
    }
}

impl DerefMut for Counted {
    fn deref_mut(&mut self) -> &mut (u32, u32) {
        self.0.set(self.0.get() + 100);
        &mut self.1
    }
}

pub fn case_through_deref() -> u32 {
    let mut w = Counted(Cell::new(0), (1, 2));
    {
        let (ref a, _) = *w;
        assert!(*a == 1);
    }
    // `ref mut` needs `deref_mut`.
    let (ref mut a, _) = *w;
    *a += 1;
    if let (ref mut a, 2) = *w {
        *a += 10;
    }
    w.0.get() * 100 + w.1.0
}

pub fn case_through_library_types() -> u32 {
    let b = Rc::new((1, Box::new(2)));
    let (ref x, ref y) = *b;
    let r = RefCell::new((1, 2));
    {
        let (ref mut a, _) = *r.borrow_mut();
        *a += 5;
    }
    let mut v = vec![Some(1), None];
    match v[0] {
        Some(ref mut x) => *x += 4,
        None => {}
    }
    (*x + **y) * 100 + r.borrow().0 * 10 + v[0].unwrap()
}

pub fn case_captures() -> u32 {
    let v = Some(Box::new(3));
    let read = || match v {
        Some(ref x) => **x,
        None => 0,
    };
    let mut p = (1, 2);
    let mut write = || {
        let (ref mut a, _) = p;
        *a += 1;
    };
    // The other field is free.
    write();
    write();
    let mut w = [1, 2];
    let mut first = || {
        let [ref mut a, _] = w;
        *a += 1;
    };
    first();
    first();
    (read() + **v.as_ref().unwrap()) * 100 + p.0 * 10 + w[0]
}

static LOG: Log = Log(Cell::new(0));
struct Log(Cell<u32>);
unsafe impl Sync for Log {}

impl Log {
    fn add(&self, n: u32) {
        self.0.set(self.0.get() * 10 + n);
    }
    fn take(&self) -> u32 {
        self.0.replace(0)
    }
}

struct D(u32);

impl Drop for D {
    fn drop(&mut self) {
        LOG.add(self.0);
    }
}

pub fn case_a_temporary_lives_on() -> u32 {
    LOG.take();
    {
        let ref a = D(1);
        let _b = D(2);
        let (ref c, _) = (D(3), 4);
        LOG.add(a.0 + c.0 + 1);
    }
    LOG.take()
}

pub fn case_drop_order() -> u32 {
    fn f((ref a, _b): (D, D), ref _c: D) {
        let _x = D(4);
        LOG.add(a.0 + 5);
    }
    LOG.take();
    f((D(1), D(2)), D(3));
    LOG.take()
}

pub fn case_list() -> u32 {
    struct Node {
        value: u32,
        next: Option<Box<Node>>,
    }
    fn push(mut n: &mut Node, value: u32) {
        while let Some(ref mut m) = n.next {
            n = m;
        }
        n.next = Some(Box::new(Node { value, next: None }));
    }
    fn sum(n: &Node) -> u32 {
        n.value + match n.next {
            Some(ref m) => 10 * sum(m),
            None => 0,
        }
    }
    let mut n = Node { value: 1, next: None };
    push(&mut n, 2);
    push(&mut n, 3);
    sum(&n)
}

pub fn case_raw_pointers() -> u32 {
    #[repr(C)]
    union U {
        a: u32,
        b: [u8; 4],
    }
    let mut x = Some(3);
    let p = &raw mut x;
    let mut u = U { a: 0x0102 };
    unsafe {
        if let Some(ref mut y) = *p {
            *y += 1;
        }
        let U { b: [ref mut low, ref next, ..] } = u;
        *low += *next;
        x.unwrap() * 1000 + u.a
    }
}

// `let .. else`: what the value leaves behind is dropped before the `else` block.

pub fn case_let_else() -> u32 {
    fn make(n: u32) -> Result<D, D> {
        if n < 5 { Ok(D(n)) } else { Err(D(n)) }
    }
    fn by_value(n: u32) {
        let _g = D(1);
        let Ok(x) = make(n) else {
            LOG.add(9);
            return;
        };
        LOG.add(x.0 + 1);
    }
    LOG.take();
    by_value(3);
    by_value(6);
    LOG.take()
}

pub fn case_let_else_ref() -> u32 {
    fn make(n: u32) -> Result<D, D> {
        if n < 5 { Ok(D(n)) } else { Err(D(n)) }
    }
    fn by_ref(n: u32) {
        let _g = D(1);
        let Ok(ref x) = make(n) else {
            LOG.add(9);
            return;
        };
        LOG.add(x.0 + 1);
    }
    LOG.take();
    by_ref(3);
    by_ref(6);
    LOG.take()
}

pub fn case_let_else_borrow() -> u32 {
    fn make(n: u32) -> Result<D, D> {
        if n < 5 { Ok(D(n)) } else { Err(D(n)) }
    }
    fn by_borrow(n: u32) {
        let Ok(x) = &make(n) else {
            LOG.add(9);
            return;
        };
        LOG.add(x.0 + 1);
    }
    LOG.take();
    by_borrow(2);
    by_borrow(7);
    LOG.take()
}
