use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::ptr;

pub fn case_volatile() -> i32 {
    let mut x = 5;
    let p = &raw mut x;
    unsafe {
        p.write_volatile(6);
        ptr::write_volatile(p, p.read_volatile() + 1);
        ptr::read_volatile(p)
    }
}

pub fn case_uninit_array() -> i32 {
    let mut a: [MaybeUninit<i32>; 4] = [const { MaybeUninit::uninit() }; 4];
    for i in 0..4 {
        a[i] = MaybeUninit::new(i as i32 * 2);
    }
    let b: [i32; 4] = unsafe { mem::transmute(a) };
    b[1] + b[3]
}

static mut COUNTER: u32 = 0;

fn tick() -> u32 {
    unsafe {
        COUNTER += 1;
        COUNTER
    }
}

pub fn case_static_mut() -> u32 {
    let a = tick();
    let b = tick();
    let p = &raw mut COUNTER;
    unsafe { *p += 10; }
    a + b * tick()
}

fn split_at_mut<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
    let len = s.len();
    let p = s.as_mut_ptr();
    assert!(mid <= len);
    unsafe { (std::slice::from_raw_parts_mut(p, mid), std::slice::from_raw_parts_mut(p.add(mid), len - mid)) }
}

pub fn case_split() -> i32 {
    let mut a = [1, 2, 3, 4, 5];
    let (x, y) = split_at_mut(&mut a, 2);
    x[0] = 10;
    y[0] = 20;
    mem::swap(&mut x[1], &mut y[2]);
    a[0] + a[1] + a[2] + a[4]
}

pub fn case_swap_replace() -> i32 {
    let mut a = Box::new(1);
    let mut b = Box::new(2);
    unsafe {
        ptr::swap(&mut a, &mut b);
        let old = ptr::replace(&mut a, Box::new(7));
        *a * 100 + *b * 10 + *old
    }
}

pub fn case_utf8() -> usize {
    let bytes = [104u8, 105, 33];
    let s: &str = unsafe { std::str::from_utf8_unchecked(&bytes) };
    s.len()
}

pub fn case_float_bits() -> i32 {
    let mut a = [0u8; 8];
    let p = a.as_mut_ptr() as *mut u32;
    unsafe {
        p.write_unaligned(0x01020304);
        p.add(1).cast::<u16>().write_unaligned(0x0506);
    }
    a[0] as i32 * 100 + a[4] as i32 * 10 + a[5] as i32
}

struct Guard<'a>(&'a mut i32);
impl<'a> Drop for Guard<'a> {
    fn drop(&mut self) {
        *self.0 += 1;
    }
}

pub fn case_manually_drop() -> i32 {
    let mut n = 0;
    {
        let mut g = ManuallyDrop::new(Guard(&mut n));
        *g.0 += 5;
        unsafe { ManuallyDrop::drop(&mut g); }
    }
    {
        let g = Guard(&mut n);
        mem::forget(g);
    }
    {
        let g = ManuallyDrop::new(Guard(&mut n));
        let g = ManuallyDrop::into_inner(g);
        drop(g);
    }
    n
}

pub fn case_unchecked() -> i32 {
    let a = [1, 2, 3];
    let i = 1;
    let mut v = vec![4, 5, 6];
    unsafe {
        *v.get_unchecked_mut(2) += 1;
        *a.get_unchecked(i) + *v.get_unchecked(2) + if i > 5 { std::hint::unreachable_unchecked() } else { 0 }
    }
}

pub fn case_align_to() -> usize {
    let a = [1u32, 2, 3];
    let (x, y, z) = unsafe { a.align_to::<u8>() };
    x.len() + y.len() * 10 + z.len()
}

trait Shape {
    unsafe fn area(self: &Self, scale: *const i32) -> i32;
}
struct Sq(i32);
impl Shape for Sq {
    unsafe fn area(&self, scale: *const i32) -> i32 {
        unsafe { self.0 * self.0 * *scale }
    }
}

pub fn case_unsafe_trait_method() -> i32 {
    let k = 3;
    unsafe { Sq(4).area(&k) }
}

pub fn case_null() -> bool {
    let p: *const i32 = ptr::null();
    let q: *mut i32 = ptr::null_mut();
    p.is_null() && q.is_null() && unsafe { p.as_ref() }.is_none() && p == q as *const i32
}

