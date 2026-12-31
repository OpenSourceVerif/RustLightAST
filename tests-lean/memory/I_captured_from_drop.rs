// Captures from a value with an implementation of `Drop`, and in conditions with patterns.
use std::cell::Cell;

struct W<'a> { c: &'a Cell<u32>, n: u32, s: String }

impl<'a> Drop for W<'a> { fn drop(&mut self) { self.c.set(self.c.get() * 10 + self.n); } }

pub fn case_copied_field() -> u32 {
    let c = Cell::new(0);
    {
        let w = W { c: &c, n: 3, s: String::new() };
        let f = move || w.n;
        let m = f() + w.n;
        drop(w);
        c.set(c.get() * 10 + m);
    }
    c.get()
}

pub fn case_moved_field() -> u32 {
    let c = Cell::new(0);
    {
        let w = W { c: &c, n: 3, s: String::from("ab") };
        let f = move || w.s.len();
        let m = f();
        drop(f);
        c.set(c.get() * 10 + m as u32);
    }
    c.get()
}

pub fn case_while_let() -> u32 {
    let mut v = vec![1, 2, 3];
    let mut f = || { let mut n = 0; while let Some(x) = v.pop() { n = n * 10 + x; } n };
    f() + v.len() as u32
}

pub fn case_if_let_chain() -> u32 {
    let p = (Some(3u32), 4u32);
    let f = || if let Some(x) = p.0 && x < p.1 { x } else { 0 };
    f() * 10 + p.1
}

struct Guard<'a>(&'a mut u64, u64);
impl Drop for Guard<'_> { fn drop(&mut self) { *self.0 += 10; } }

pub fn case_behind_a_reference_in_it() -> (u64, usize) {
    let mut x: u64 = 1;
    let n = Guard(&mut x, 2);
    let g = move || *n.0 + 1;
    let y = g();
    let size = std::mem::size_of_val(&g);
    drop(g);
    (x * 100 + y, size)
}
