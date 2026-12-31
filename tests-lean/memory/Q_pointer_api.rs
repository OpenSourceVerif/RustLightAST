// Q. functions for raw pointers

use std::mem::{needs_drop, take};
use std::ptr::{self, NonNull};
use std::rc::Rc;

#[derive(Clone, Copy)]
#[repr(C)]
struct Point {
    x: u8,
    y: u32,
}

struct WithBox {
    b: Box<i32>,
}

struct D(i32);

impl Drop for D {
    fn drop(&mut self) {}
}

pub fn case_write_bytes() -> [u16; 3] {
    let mut a: [u16; 3] = [1, 2, 3];
    unsafe {
        ptr::write_bytes(&raw mut a as *mut u16, 0xff, 2);
    }
    a
}

pub fn case_write_bytes_method() -> [u8; 4] {
    let mut a: [u8; 4] = [1, 2, 3, 4];
    let p: *mut u8 = &raw mut a as *mut u8;
    unsafe {
        p.add(1).write_bytes(7, 2);
    }
    a
}

pub fn case_write_bytes_of_a_struct() -> (u8, u32) {
    let mut p: Point = Point { x: 1, y: 2 };
    unsafe {
        (&raw mut p).write_bytes(0, 1);
    }
    (p.x, p.y)
}

pub fn case_write_no_bytes() -> i32 {
    let mut x: i32 = 5;
    unsafe {
        (&raw mut x).write_bytes(1, 0);
    }
    x
}

pub fn case_read_unaligned() -> u32 {
    let a: [u8; 5] = [0, 1, 0, 0, 0];
    let p: *const u8 = &raw const a as *const u8;
    unsafe { ptr::read_unaligned(p.add(1) as *const u32) }
}

pub fn case_write_unaligned() -> [u8; 6] {
    let mut a: [u8; 6] = [9; 6];
    let p: *mut u8 = &raw mut a as *mut u8;
    unsafe {
        ptr::write_unaligned(p.add(1) as *mut u32, 0x04030201);
    }
    a
}

pub fn case_volatile() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    unsafe {
        p.write_volatile(p.read_volatile() + 1);
        ptr::write_volatile(p, ptr::read_volatile(p) * 2);
    }
    x
}

pub fn case_copy_to() -> [i32; 4] {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        p.copy_to(p.add(1), 3);
    }
    a
}

pub fn case_copy_from() -> [i32; 4] {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        p.copy_from(p.add(1), 3);
    }
    a
}

pub fn case_copy_nonoverlapping_methods() -> [i32; 4] {
    let a: [i32; 2] = [1, 2];
    let mut b: [i32; 4] = [0; 4];
    let p: *const i32 = &raw const a as *const i32;
    let q: *mut i32 = &raw mut b as *mut i32;
    unsafe {
        p.copy_to_nonoverlapping(q, 2);
        q.add(2).copy_from_nonoverlapping(p, 2);
    }
    b
}

pub fn case_copy_nothing() -> i32 {
    let p: *const i32 = ptr::dangling();
    let mut x: i32 = 5;
    unsafe {
        ptr::copy_nonoverlapping(p, &raw mut x, 0);
    }
    x
}

pub fn case_slice_from_raw_parts() -> (usize, i32) {
    let a: [i32; 4] = [1, 2, 3, 4];
    let s: *const [i32] = ptr::slice_from_raw_parts(&raw const a[1], 2);
    unsafe { (s.len(), (*s)[1]) }
}

pub fn case_slice_from_raw_parts_mut() -> [i32; 3] {
    let mut a: [i32; 3] = [1, 2, 3];
    let s: *mut [i32] = ptr::slice_from_raw_parts_mut(&raw mut a as *mut i32, 2);
    unsafe {
        (*s)[0] = 5;
        (*s)[1] += 5;
    }
    a
}

// The length is a part of the pointer, no memory is read.
pub fn case_length_of_a_slice_without_memory() -> usize {
    let s: *const [i32] = ptr::slice_from_raw_parts(ptr::null(), 7);
    s.len()
}

pub fn case_start_of_a_raw_slice() -> i32 {
    let a: [i32; 3] = [1, 2, 3];
    let s: *const [i32] = &a[1..];
    let p: *const i32 = s as *const i32;
    unsafe { *p }
}

pub fn case_as_ref() -> [bool; 2] {
    let x: i32 = 5;
    let p: *const i32 = &x;
    let q: *const i32 = ptr::null();
    unsafe {
        let r: Option<&i32> = p.as_ref();
        let some: bool = match r {
            Some(y) => *y == 5,
            None => false,
        };
        [some, q.as_ref().is_some()]
    }
}

pub fn case_as_mut() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    let q: *mut i32 = ptr::null_mut();
    unsafe {
        if let Some(r) = p.as_mut() {
            *r += 1;
        }
        if let Some(r) = q.as_mut() {
            *r += 1;
        }
    }
    x
}

pub fn case_nonnull_arithmetic() -> i32 {
    let mut a: [i32; 3] = [1, 2, 3];
    let p: NonNull<i32> = NonNull::new(&raw mut a as *mut i32).unwrap();
    unsafe {
        let q: NonNull<i32> = p.add(2);
        q.write(p.read() + 7);
        q.sub(1).write(5);
    }
    a[0] * 100 + a[1] * 10 + a[2]
}

pub fn case_nonnull_cast() -> u8 {
    let mut x: u32 = 0x04030201;
    let p: NonNull<u32> = NonNull::from(&mut x);
    let q: NonNull<u8> = p.cast::<u8>();
    unsafe { q.add(1).read() }
}

pub fn case_nonnull_equal() -> [bool; 2] {
    let mut a: [i32; 2] = [1, 2];
    let p: NonNull<i32> = NonNull::new(&raw mut a as *mut i32).unwrap();
    let q: NonNull<i32> = p;
    [p == q, p == unsafe { q.add(1) }]
}

pub fn case_from_ref() -> i32 {
    let x: i32 = 5;
    let p: *const i32 = ptr::from_ref(&x);
    unsafe { *p }
}

pub fn case_from_mut() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = ptr::from_mut(&mut x);
    unsafe {
        *p += 1;
    }
    x
}

pub fn case_eq() -> [bool; 3] {
    let a: [i32; 2] = [1, 1];
    let p: *const i32 = &a[0];
    [
        ptr::eq(&a[0], &a[0]),
        ptr::eq(&a[0], &a[1]),
        ptr::eq(p, &a[0]),
    ]
}

// Slices are equal only if their lengths are too.
pub fn case_eq_of_slices() -> [bool; 2] {
    let a: [i32; 3] = [1, 2, 3];
    let s: &[i32] = &a[0..2];
    [ptr::eq(s, &a[0..2]), ptr::eq(s, &a[0..3])]
}

pub fn case_swap_of_boxes() -> i32 {
    let mut a: Box<i32> = Box::new(1);
    let mut b: Box<i32> = Box::new(2);
    unsafe {
        ptr::swap(&raw mut a, &raw mut b);
    }
    *a * 10 + *b
}

pub fn case_swap_with_itself() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    unsafe {
        ptr::swap(p, p);
    }
    x
}

// The part in the middle belongs to both arrays: the second one wins.
pub fn case_swap_overlapping() -> [i32; 4] {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        ptr::swap(p as *mut [i32; 3], p.add(1) as *mut [i32; 3]);
    }
    a
}

pub fn case_swap_nonoverlapping() -> [i32; 4] {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        ptr::swap_nonoverlapping(p, p.add(2), 2);
    }
    a
}

pub fn case_get_unchecked() -> i32 {
    let a: [i32; 3] = [1, 2, 3];
    let s: &[i32] = &a[1..];
    unsafe { *a.get_unchecked(2) * 10 + *s.get_unchecked(0) }
}

pub fn case_get_unchecked_mut() -> [i32; 3] {
    let mut a: [i32; 3] = [1, 2, 3];
    let s: &mut [i32] = &mut a;
    unsafe {
        *s.get_unchecked_mut(1) = 5;
        *s.get_unchecked_mut(2) += 5;
    }
    a
}

pub fn case_as_ptr_range() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    let range: std::ops::Range<*const i32> = a.as_ptr_range();
    let mut p: *const i32 = range.start;
    let mut n: i32 = 0;
    while p != range.end {
        unsafe {
            n = n * 10 + *p;
            p = p.add(1);
        }
    }
    n
}

pub fn case_cast() -> (u16, u8) {
    let mut x: u32 = 0x04030201;
    let p: *mut u32 = &raw mut x;
    let q: *const u32 = &raw const x;
    unsafe { (p.cast::<u16>().add(1).read(), q.cast::<u8>().read()) }
}

pub fn case_drop_in_place() -> usize {
    let a: Rc<i32> = Rc::new(1);
    let mut b: std::mem::ManuallyDrop<Rc<i32>> = std::mem::ManuallyDrop::new(Rc::clone(&a));
    unsafe {
        ptr::drop_in_place(&raw mut *b);
    }
    Rc::strong_count(&a)
}

pub fn case_drop_in_place_of_a_slice() -> usize {
    let a: Rc<i32> = Rc::new(1);
    let mut v: Vec<Rc<i32>> = vec![Rc::clone(&a), Rc::clone(&a), Rc::clone(&a)];
    unsafe {
        v.set_len(1);
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(v.as_mut_ptr().add(1), 2));
    }
    Rc::strong_count(&a)
}

pub fn case_take() -> (usize, usize, bool) {
    let mut v: Vec<i32> = vec![1, 2, 3];
    let mut b: bool = true;
    let w: Vec<i32> = take(&mut v);
    take(&mut b);
    (w.len(), v.len(), b)
}

pub fn case_take_an_option() -> i32 {
    let mut o: Option<Box<i32>> = Some(Box::new(5));
    let p: Option<Box<i32>> = take(&mut o);
    if o.is_none() { *p.unwrap() } else { 0 }
}

pub fn case_needs_drop() -> [bool; 8] {
    [
        needs_drop::<i32>(),
        needs_drop::<Point>(),
        needs_drop::<&Box<i32>>(),
        needs_drop::<Box<i32>>(),
        needs_drop::<WithBox>(),
        needs_drop::<D>(),
        needs_drop::<[D; 2]>(),
        needs_drop::<Option<Vec<i32>>>(),
    ]
}

pub fn case_needs_no_drop() -> [bool; 3] {
    [
        needs_drop::<std::mem::ManuallyDrop<D>>(),
        needs_drop::<std::mem::MaybeUninit<Box<i32>>>(),
        needs_drop::<*mut D>(),
    ]
}

pub fn case_unwrap_unchecked() -> i32 {
    let o: Option<i32> = Some(5);
    let r: Result<i32, bool> = Ok(6);
    unsafe { o.unwrap_unchecked() * 10 + r.unwrap_unchecked() }
}

pub fn case_unreachable_unchecked_not_reached() -> i32 {
    fn half(n: i32) -> i32 {
        match n % 2 {
            0 => n / 2,
            _ => unsafe { std::hint::unreachable_unchecked() },
        }
    }
    half(10)
}

pub fn case_unchecked_arithmetic() -> (u8, i32, usize) {
    unsafe {
        (
            250u8.unchecked_add(5),
            (-5i32).unchecked_sub(3),
            6usize.unchecked_mul(7),
        )
    }
}
