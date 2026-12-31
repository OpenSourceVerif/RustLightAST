// Captures through references, `Box`, methods, patterns and other closures; their order.
use std::cell::{Cell, RefCell};

use std::rc::Rc;

struct D<'a>(&'a Cell<u32>, u32);

impl<'a> Drop for D<'a> { fn drop(&mut self) { self.0.set(self.0.get() * 10 + self.1); } }

struct P<'a> { x: D<'a>, y: D<'a>, z: D<'a> }

struct S { x: u32, y: String, v: Vec<u32> }

fn s() -> S { S { x: 3, y: String::from("abc"), v: vec![1, 2, 3] } }

#[repr(packed)]
struct K { a: u8, b: u32, c: String }

pub fn case_order_of_fields() -> u32 {
    let c = Cell::new(0);
    {
        let p = P { x: D(&c, 1), y: D(&c, 2), z: D(&c, 3) };
        let q = D(&c, 4);
        let f = move || q.1 + p.z.1 + p.x.1;
        let n = f();
        drop(f);
        c.set(c.get() * 10 + n);
        c.set(c.get() * 10 + p.y.1);
    }
    c.get()
}

pub fn case_order_moved() -> u32 {
    let c = Cell::new(0);
    {
        let p = P { x: D(&c, 1), y: D(&c, 2), z: D(&c, 3) };
        let q = D(&c, 4);
        let f = || { if c.get() == 0 { let _a = p.z; let _b = q; let _c = p.x; } };
        drop(f);
        c.set(c.get() * 10 + p.y.1);
    }
    c.get()
}

pub fn case_method_through_reference() -> usize {
    fn make<'a>(s: &'a S) -> Box<dyn Fn() -> usize + 'a> { Box::new(|| s.y.len() * 10 + s.v.len()) }
    let s = s();
    make(&s)()
}

pub fn case_argument_through_reference() -> usize {
    fn count(s: &S) -> usize { s.v.len() }
    fn make<'a>(s: &'a S) -> Box<dyn Fn() -> usize + 'a> { Box::new(|| count(s)) }
    let s = s();
    make(&s)()
}

pub fn case_index_through_reference() -> u32 {
    fn make<'a>(v: &'a [u32]) -> Box<dyn Fn(usize) -> u32 + 'a> { Box::new(|i| v[i]) }
    make(&[4, 5, 6])(1)
}

pub fn case_index_through_mut() -> u32 {
    fn make<'a>(v: &'a mut [u32]) -> Box<dyn FnMut(usize) + 'a> { Box::new(|i| v[i] += 1) }
    let mut v = [4, 5, 6];
    let mut f = make(&mut v);
    f(1);
    f(1);
    drop(f);
    v[1]
}

pub fn case_match_through_reference() -> u32 {
    fn make<'a>(o: &'a Option<u32>) -> Box<dyn Fn() -> u32 + 'a> { Box::new(|| match o { Some(x) => *x, None => 0 }) }
    make(&Some(8))()
}

pub fn case_let_through_reference() -> usize {
    fn make<'a>(s: &'a S) -> Box<dyn Fn() -> usize + 'a> { Box::new(|| { let S { x, y, .. } = s; *x as usize + y.len() }) }
    let s = s();
    make(&s)()
}

pub fn case_let_through_mut() -> usize {
    let mut s = s();
    let r = &mut s;
    let mut f = || { let S { x, y, .. } = r; *x += 1; y.push('d'); };
    f();
    f();
    r.x as usize * 10 + r.y.len()
}

pub fn case_nested() -> u32 {
    fn make<'a>(s: &'a mut S) -> Box<dyn FnMut() -> u32 + 'a> {
        Box::new(|| { let mut g = || { s.x += 1; s.v[0] += s.x; }; g(); g(); s.v[0] })
    }
    let mut s = s();
    let n = make(&mut s)();
    n * 10 + s.x
}

pub fn case_nested_move() -> usize {
    let s = s();
    let f = || { let g = move || s.y.len(); g() };
    let n = f();
    n * 10 + s.v.len()
}

pub fn case_box_part() -> usize {
    let b = Box::new(s());
    let f = || b.y.len();
    let g = || b.v.len();
    f() * 10 + g()
}

pub fn case_box_moved_out() -> usize {
    let b = Box::new((String::from("ab"), 1u32));
    let f = || { let s = b.0; s.len() };
    f()
}

pub fn case_rc() -> usize {
    let r = Rc::new(s());
    let f = || r.y.len();
    let n = f();
    let g = move || r.v.len();
    n * 10 + g()
}

pub fn case_ref_cell() -> u32 {
    let c = RefCell::new(s());
    let mut f = || c.borrow_mut().x += 1;
    f();
    f();
    let n = c.borrow().x;
    n
}

pub fn case_raw_pointer_returned() -> u32 {
    fn make(p: *mut u32) -> Box<dyn Fn()> { Box::new(move || unsafe { *p += 1 }) }
    let mut x = 1;
    let f = make(&mut x);
    f();
    f();
    x
}

pub fn case_packed() -> u32 {
    let k = K { a: 1, b: 70000, c: String::from("abc") };
    let f = || k.b + k.a as u32;
    let n = f();
    let g = || { let c = k.c; c.len() as u32 };
    n + g()
}

pub fn case_reference_replaced() -> u32 {
    let (a, b) = (1u32, 2u32);
    let mut r = &a;
    let mut f = || { let n = *r; r = &b; n };
    f() * 10 + f()
}

pub fn case_disjoint_borrows() -> usize {
    let mut s = s();
    let r = &mut s;
    let x = &mut r.x;
    let f = || r.y.len() + r.v.len();
    *x += 1;
    let n = f();
    *x += 1;
    n * 10 + r.x as usize
}

pub fn case_double_reference() -> u32 {
    fn make<'a>(s: &'a &'a mut S) -> Box<dyn Fn() -> u32 + 'a> { Box::new(|| s.x) }
    let mut s = s();
    make(&&mut s)()
}

pub fn case_other_part_written() -> usize {
    let mut s = s();
    let p = &raw mut s;
    let r = unsafe { &(*p).y };
    let f = || r.len();
    unsafe { (*p).x = 9; }
    f() + s.x as usize
}
