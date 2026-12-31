// L. Functions with a calling convention

use std::mem;

extern "C" fn next(x: u32) -> u32 {
    x + 1
}

extern "C" fn double(x: u32) -> u32 {
    x * 2
}

unsafe extern "C" fn first(p: *const u32) -> u32 {
    unsafe { *p }
}

extern "Rust" fn plain(x: u32) -> u32 {
    x
}

struct Table {
    call: Option<extern "C" fn(u32) -> u32>,
    read: unsafe extern "C" fn(*const u32) -> u32,
}

pub fn case_pointers() -> u32 {
    let f: extern "C" fn(u32) -> u32 = next;
    let g: unsafe extern "C" fn(u32) -> u32 = f;
    let h: fn(u32) -> u32 = plain;
    let i: extern fn(u32) -> u32 = double;
    f(1) + unsafe { g(2) } + h(3) + i(4) + next(5)
}

pub fn case_table() -> u32 {
    let t = Table { call: Some(next), read: first };
    let n = 7;
    t.call.map(|f| f(n)).unwrap() + unsafe { (t.read)(&n) }
}

pub fn case_array() -> u32 {
    let fs = [next, double];
    let mut n = 3;
    for f in fs.iter() {
        n = f(n);
    }
    n
}

pub fn case_method() -> u32 {
    trait Step {
        extern "C" fn step(x: u32) -> u32;
    }
    struct Three;
    impl Step for Three {
        extern "C" fn step(x: u32) -> u32 {
            x + 3
        }
    }
    let f: extern "C" fn(u32) -> u32 = Three::step;
    f(1) + Three::step(2)
}

pub fn case_there_and_back() -> u32 {
    let f: extern "C" fn(u32) -> u32 = next;
    unsafe {
        let g: fn(u32) -> u32 = mem::transmute(f);
        let h: extern "C" fn(u32) -> u32 = mem::transmute(g);
        h(1)
    }
}
