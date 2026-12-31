// Bytes that come through a raw pointer to where a value was moved out are not the variable's: they are not dropped.

use std::cell::Cell;
use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::ptr;

pub struct K<'a> {
    a: u64,
    o: &'a Cell<u64>,
}

impl<'a> Drop for K<'a> {
    fn drop(&mut self) {
        self.o.set(self.o.get() * 31 + self.a);
    }
}

pub struct W<'a> {
    d: K<'a>,
    n: u64,
}

pub fn case_copy() -> u64 {
    let o = Cell::new(0);
    unsafe {
        let s = ManuallyDrop::new(K { a: 5, o: &o });
        let mut x = K { a: 1, o: &o };
        let p = &raw mut x;
        mem::forget(x);
        ptr::copy(&raw const *s, p, 1);
    }
    o.get()
}

pub fn case_copy_nonoverlapping() -> u64 {
    let o = Cell::new(0);
    unsafe {
        let s = ManuallyDrop::new(K { a: 5, o: &o });
        let mut x = K { a: 1, o: &o };
        let p = &raw mut x;
        drop(x);
        ptr::copy_nonoverlapping(&raw const *s, p, 1);
    }
    o.get()
}

pub fn case_bytes() -> u64 {
    let o = Cell::new(0);
    unsafe {
        let s = ManuallyDrop::new(K { a: 5, o: &o });
        let mut x = K { a: 1, o: &o };
        let p = &raw mut x;
        let y = x;
        for i in 0..mem::size_of::<K>() {
            *(p as *mut MaybeUninit<u8>).add(i) = *(&raw const *s as *const MaybeUninit<u8>).add(i);
        }
    }
    o.get()
}

pub fn case_swap() -> u64 {
    let o = Cell::new(0);
    unsafe {
        let mut s = ManuallyDrop::new(Some(K { a: 5, o: &o }));
        let mut x = Some(K { a: 1, o: &o });
        let p = &raw mut x;
        mem::forget(x);
        ptr::swap(p, &raw mut *s);
    }
    o.get()
}

pub fn case_field() -> u64 {
    let o = Cell::new(0);
    unsafe {
        let s = ManuallyDrop::new(K { a: 5, o: &o });
        let mut x = W { d: K { a: 1, o: &o }, n: 2 };
        let p = &raw mut x.d;
        mem::forget(x.d);
        ptr::copy(&raw const *s, p, 1);
    }
    o.get()
}

pub fn case_field_of_all() -> u64 {
    let o = Cell::new(0);
    unsafe {
        let s = ManuallyDrop::new(W { d: K { a: 5, o: &o }, n: 3 });
        let mut x = W { d: K { a: 1, o: &o }, n: 2 };
        let p = &raw mut x;
        mem::forget(x.d);
        ptr::copy(&raw const *s, p, 1);
    }
    o.get()
}

pub fn case_box() -> u64 {
    unsafe {
        let mut x: Box<u64> = Box::new(7);
        let p = &raw mut x;
        let y = ManuallyDrop::new(x);
        ptr::copy(&raw const *y, p, 1);
        drop(ManuallyDrop::into_inner(y));
        3
    }
}

pub fn case_write_works() -> u64 {
    let o = Cell::new(0);
    unsafe {
        let mut x = K { a: 1, o: &o };
        let p = &raw mut x;
        mem::forget(x);
        ptr::write(p, K { a: 5, o: &o });
    }
    o.get()
}

pub fn case_in_box_works() -> u64 {
    let o = Cell::new(0);
    unsafe {
        let s = ManuallyDrop::new(K { a: 5, o: &o });
        let mut x = Box::new(K { a: 1, o: &o });
        let p = &raw mut *x;
        mem::forget(*x);
        ptr::copy(&raw const *s, p, 1);
    }
    o.get()
}

pub fn case_one_byte() -> u64 {
    let o = Cell::new(0);
    unsafe {
        let mut x = W { d: K { a: 1, o: &o }, n: 2 };
        let p = &raw mut x.d;
        mem::forget(x.d);
        *(p as *mut u8) = 77;
    }
    o.get()
}
