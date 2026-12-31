// The size of a closure is that of what it captures.
use std::mem::{size_of_val, align_of_val};

struct S { a: u8, b: u64, c: String }

fn s() -> S { S { a: 1, b: 2, c: String::from("abc") } }

pub fn case_by_reference() -> usize {
    let s = s();
    let f = || s.a as usize + s.b as usize;
    size_of_val(&f) * 10 + f()
}

pub fn case_through_reference() -> usize {
    let s = s();
    let r = &s;
    let f = || r.a as usize + r.b as usize + r.c.len();
    size_of_val(&f) * 10 + f()
}

pub fn case_through_mut() -> usize {
    let mut s = s();
    let r = &mut s;
    let mut f = || { r.a += 1; r.b += 1; r.a as usize };
    f();
    size_of_val(&f) * 10 + f()
}

pub fn case_moved() -> usize {
    let s = s();
    let f = move || s.a as usize + s.c.len();
    size_of_val(&f) * 100 + align_of_val(&f) * 10 + f()
}

pub fn case_moved_reference() -> usize {
    let s = s();
    let r = &s;
    let f = move || r.a as usize + r.c.len();
    size_of_val(&f) * 10 + f()
}

pub fn case_slice() -> usize {
    let v = [1u32, 2, 3];
    let r = &v[1..];
    let f = || r.len();
    let g = || r[0] as usize;
    let h = move || r[1] as usize;
    size_of_val(&f) * 10000 + size_of_val(&g) * 100 + size_of_val(&h) + f() + g() + h()
}

pub fn case_str() -> usize {
    let t = "abc";
    let f = || t.len();
    let g = || { let u = t; u.len() };
    size_of_val(&f) * 100 + size_of_val(&g) + f() + g()
}

pub fn case_pattern() -> usize {
    let p = (1u8, 2u64, String::from("a"));
    let f = || { let (a, _, c) = &p; *a as usize + c.len() };
    let g = move || { let (a, b, _) = p; a as usize + b as usize };
    size_of_val(&f) * 1000 + size_of_val(&g) * 10 + f() + g()
}

pub fn case_nested() -> usize {
    let s = s();
    let f = || { let g = || s.a as usize + s.b as usize; size_of_val(&g) * 10 + g() };
    size_of_val(&f) * 1000 + f()
}

pub fn case_box() -> usize {
    let b = Box::new(s());
    let f = || b.a as usize + b.b as usize;
    let n = size_of_val(&f) * 10 + f();
    let g = move || b.a as usize;
    n * 1000 + size_of_val(&g) * 10 + g()
}

pub fn case_while_let() -> usize {
    let mut o = Some(3);
    let r = &mut o;
    let mut f = || { let mut n = 0; while let Some(x) = r { n += *x; *r = None; } n };
    f() * 100 + size_of_val(&f)
}

pub fn case_match() -> usize {
    let o = (Some(3usize), 4usize);
    let r = &o;
    let f = || match r { (Some(x), y) => x + y, (None, y) => *y };
    let g = || match o { (Some(x), _) => x, (None, _) => 0 };
    size_of_val(&f) * 1000 + size_of_val(&g) * 100 + f() + g()
}
