// A `Vec` drops its elements also if these have no bytes
use std::cell::Cell;

use std::mem::ManuallyDrop;

struct Z<'a>(&'a Cell<u32>);

impl<'a> Drop for Z<'a> { fn drop(&mut self) { self.0.set(self.0.get() + 1); } }

static mut N: u32 = 0;

struct E;

impl Drop for E { fn drop(&mut self) { unsafe { N += 1; } } }

// expect: u32 3
pub fn case_zst_vec() -> u32 {
    unsafe { N = 0; }
    let v: Vec<E> = vec![E, E, E];
    drop(v);
    unsafe { N }
}

// expect: u32 12
pub fn case_zst_push_pop() -> u32 {
    unsafe { N = 0; }
    let mut v: Vec<E> = Vec::new();
    v.push(E);
    v.push(E);
    let c: usize = v.capacity();
    let x: Option<E> = v.pop();
    let a: u32 = unsafe { N };
    drop(x);
    let b: u32 = unsafe { N };
    drop(v);
    unsafe { a * 100 + b * 10 + N + (c == usize::MAX) as u32 - 1 }
}

// expect: u32 2
pub fn case_zst_from_raw() -> u32 {
    unsafe { N = 0; }
    let v: ManuallyDrop<Vec<E>> = ManuallyDrop::new(vec![E, E]);
    let w: Vec<E> = unsafe { Vec::from_raw_parts(v.as_ptr() as *mut E, 2, 2) };
    drop(w);
    unsafe { N }
}

// expect: u32 3
pub fn case_zst_box_slice() -> u32 {
    unsafe { N = 0; }
    let v: Vec<E> = vec![E, E, E];
    let b: Box<[E]> = v.into_boxed_slice();
    let n: usize = b.len();
    drop(b);
    unsafe { N * (n == 3) as u32 }
}

// expect: u32 4
pub fn case_zst_index() -> u32 {
    unsafe { N = 0; }
    let mut v: Vec<E> = vec![E, E];
    v[1] = E;
    let a: u32 = unsafe { N };
    drop(v);
    unsafe { N + a }
}

// expect: u32 2
pub fn case_drop_in_vec() -> u32 {
    let c: Cell<u32> = Cell::new(0);
    { let _v: Vec<Z<'_>> = vec![Z(&c), Z(&c)]; }
    c.get()
}

// expect: u32 1
pub fn case_zst_uninit_len() -> u32 {
    unsafe { N = 0; }
    let mut v: Vec<E> = Vec::new();
    unsafe { v.set_len(1); }
    drop(v);
    unsafe { N }
}
