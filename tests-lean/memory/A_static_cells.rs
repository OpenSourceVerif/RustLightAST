// Statics that have cells in them and other parts.
use std::sync::atomic::{AtomicI32, Ordering};

struct Both { n: i32, c: AtomicI32 }

static X: Both = Both { n: 1, c: AtomicI32::new(2) };

static A: AtomicI32 = AtomicI32::new(5);

static P: (i32, AtomicI32) = (0, AtomicI32::new(1));

static mut M: (i32, i32) = (1, 2);

pub fn case_write_to_the_cell() -> i32 {
    X.c.store(7, Ordering::SeqCst);
    X.c.fetch_add(1, Ordering::SeqCst);
    X.n + X.c.load(Ordering::SeqCst)
}

pub fn case_write_all_of_a_cell() -> i32 {
    let p = &raw const A;
    unsafe { p.cast_mut().write(AtomicI32::new(9)); }
    A.load(Ordering::SeqCst)
}

pub fn case_write_the_cell_by_a_pointer() -> i32 {
    let p = &raw const P.1;
    unsafe { p.cast_mut().write(AtomicI32::new(9)); }
    P.1.load(Ordering::SeqCst) + P.0
}

pub fn case_static_mut() -> i32 {
    let p = &raw mut M;
    unsafe { (*p).0 = 5; let q = &raw mut M.1; *q += 1; *p = (M.0 + 1, M.1 + 1); M.0 * 10 + M.1 }
}

pub fn case_same_address() -> bool {
    let p = &raw const X; let q = &X as *const Both;
    let mut same = true;
    for _ in 0..50 { same = same && p == &raw const X; }
    same && p == q
}
