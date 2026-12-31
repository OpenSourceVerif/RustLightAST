// C. Pointers that are only an address, and values without bytes

use std::ptr::{self, NonNull};

pub fn case_dangling_unit() -> bool {
    let p: *const () = NonNull::<()>::dangling().as_ptr();
    unsafe { let r: &() = &*p; *r; true }
}

pub fn case_dangling_empty_slice() -> usize {
    let p: NonNull<u32> = NonNull::dangling();
    let s: *const [u32] = ptr::slice_from_raw_parts(p.as_ptr(), 0);
    let r: &[u32] = unsafe { &*s };
    r.len()
}

pub fn case_dangling_nonnull_slice() -> usize {
    let s: NonNull<[u32]> = NonNull::slice_from_raw_parts(NonNull::dangling(), 0);
    unsafe { s.as_ref().len() + s.len() }
}

pub fn case_number_unit() -> usize {
    let p: *mut () = ptr::without_provenance_mut(16);
    unsafe { *p = (); let r: &mut () = &mut *p; *r = (); }
    p as usize
}

pub fn case_empty_array_behind_a_number() -> usize {
    let p: *const [u64; 0] = ptr::without_provenance(8);
    unsafe { (*p).len() + (&*p).len() }
}

pub fn case_null_slice() -> usize {
    let p: *const [i32] = ptr::slice_from_raw_parts(ptr::null::<i32>(), 3);
    p.len() + p.is_null() as usize + (p as *const i32).is_null() as usize
}

pub fn case_null_slice_compared() -> bool {
    let p: *const [i32] = ptr::slice_from_raw_parts(ptr::null::<i32>(), 3);
    let q: *const [i32] = ptr::slice_from_raw_parts(ptr::null::<i32>(), 2);
    p != q && p == p && p as *const i32 == q as *const i32
}

pub fn case_null_slice_as_reference() -> bool {
    let p: *const [i32] = ptr::slice_from_raw_parts(ptr::null::<i32>(), 3);
    p.is_null()
}

pub fn case_from_numbers() -> usize {
    unsafe { std::mem::transmute::<[usize; 2], *const [u32]>([4, 3]).len() }
}

pub fn case_to_numbers() -> usize {
    let p: *const [u32] = ptr::slice_from_raw_parts(ptr::without_provenance::<u32>(16), 3);
    let a: [usize; 2] = unsafe { std::mem::transmute::<*const [u32], [usize; 2]>(p) };
    a[0] * 10 + a[1]
}

pub fn case_iterator_over_units() -> usize {
    let v: Vec<()> = vec![(), (), ()];
    let mut n: usize = 0;
    for _x in &v { n += 1; }
    n + v.len()
}

pub fn case_box_of_a_unit() -> usize {
    let b: Box<()> = Box::new(());
    let p: *mut () = Box::into_raw(b);
    let c: Box<()> = unsafe { Box::from_raw(p) };
    let d: Box<()> = unsafe { Box::from_raw(NonNull::dangling().as_ptr()) };
    { *c; *d; size_of_val(&c) }
}

pub fn case_box_of_an_empty_slice() -> usize {
    let p: *mut [u32] = ptr::slice_from_raw_parts_mut(NonNull::dangling().as_ptr(), 0);
    let b: Box<[u32]> = unsafe { Box::from_raw(p) };
    let e: Box<[u32]> = Vec::new().into_boxed_slice();
    b.len() + e.len()
}

pub fn case_empty_vec_pointer() -> usize {
    let v: Vec<u64> = Vec::new();
    let s: &[u64] = unsafe { std::slice::from_raw_parts(v.as_ptr(), 0) };
    s.len() + (v.as_ptr() as usize % 8)
}
