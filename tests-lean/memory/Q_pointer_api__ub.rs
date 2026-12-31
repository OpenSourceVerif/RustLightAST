// Q. functions for raw pointers whose conditions do not hold

use std::ptr::{self, NonNull};

// expect: ub other
pub fn case_unreachable_unchecked() -> i32 {
    fn half(n: i32) -> i32 {
        match n % 2 {
            0 => n / 2,
            _ => unsafe { std::hint::unreachable_unchecked() },
        }
    }
    half(11)
}

// expect: ub other
pub fn case_unwrap_unchecked_of_none() -> i32 {
    let o: Option<i32> = None;
    unsafe { o.unwrap_unchecked() }
}

// expect: ub other
pub fn case_unwrap_unchecked_of_err() -> i32 {
    let r: Result<i32, i32> = Err(1);
    unsafe { r.unwrap_unchecked() }
}

// expect: ub other
pub fn case_unchecked_add() -> u8 {
    unsafe { 250u8.unchecked_add(6) }
}

// expect: ub other
pub fn case_unchecked_sub() -> usize {
    let n: usize = 3;
    unsafe { n.unchecked_sub(4) }
}

// expect: ub other
pub fn case_unchecked_mul() -> i32 {
    unsafe { i32::MAX.unchecked_mul(2) }
}

// expect: ub other
pub fn case_overlapping_copy() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        ptr::copy_nonoverlapping(p, p.add(1), 2);
    }
    a[1]
}

// expect: ub other
pub fn case_overlap_of_one_byte() -> u8 {
    let mut a: [u8; 7] = [1; 7];
    let p: *mut u8 = &raw mut a as *mut u8;
    unsafe {
        p.copy_to_nonoverlapping(p.add(3), 4);
    }
    a[3]
}

// expect: ub other
pub fn case_copy_to_the_same_place() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    unsafe {
        ptr::copy_nonoverlapping(p, p, 1);
    }
    x
}

// expect: ub bounds
pub fn case_copy_too_much() -> i32 {
    let a: [i32; 3] = [1, 2, 3];
    let mut b: [i32; 2] = [0; 2];
    unsafe {
        ptr::copy_nonoverlapping(&raw const a as *const i32, &raw mut b as *mut i32, 3);
    }
    b[0]
}

// expect: ub bounds
pub fn case_write_too_many_bytes() -> u32 {
    let mut x: u32 = 5;
    unsafe {
        ptr::write_bytes(&raw mut x, 0, 2);
    }
    x
}

// The bytes are written, but the bool has no value for them.
// expect: ub invalid
pub fn case_write_bytes_makes_no_bool() -> bool {
    let mut b: bool = true;
    unsafe {
        ptr::write_bytes(&raw mut b, 0xff, 1);
    }
    b
}

// expect: ub null
pub fn case_write_bytes_makes_a_null_box() {
    let mut b: Box<i32> = Box::new(5);
    unsafe {
        ptr::write_bytes(&raw mut b, 0, 1);
    }
    drop(b);
}

// expect: ub dangling
pub fn case_as_ref_after_free() -> bool {
    let p: *mut i32 = Box::into_raw(Box::new(5));
    unsafe {
        drop(Box::from_raw(p));
        p.as_ref().is_some()
    }
}

// expect: ub null
pub fn case_as_ref_of_dangling() -> bool {
    let p: *const i32 = ptr::dangling();
    unsafe { p.as_ref().is_some() }
}

// expect: ub bounds
pub fn case_reference_to_a_long_slice() -> usize {
    let a: [i32; 3] = [1, 2, 3];
    let s: *const [i32] = ptr::slice_from_raw_parts(&raw const a as *const i32, 4);
    let r: &[i32] = unsafe { &*s };
    r.len()
}

// expect: ub bounds
pub fn case_nonnull_add() -> bool {
    let mut x: i32 = 5;
    let p: NonNull<i32> = NonNull::from(&mut x);
    let q: NonNull<i32> = unsafe { p.add(2) };
    p == q
}

// expect: ub null
pub fn case_nonnull_dangling() -> i32 {
    let p: NonNull<i32> = NonNull::dangling();
    unsafe { p.read() }
}

// expect: ub bounds
pub fn case_swap_behind_the_end() -> i32 {
    let mut a: [i32; 2] = [1, 2];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        ptr::swap(p, p.add(2));
    }
    a[0]
}

// Half an element is no distance.
// expect: ub other
pub fn case_distance_with_a_rest() -> isize {
    let a: [u32; 2] = [1, 2];
    let p: *const u32 = &raw const a as *const u32;
    let q: *const u32 = (p as *const u8).wrapping_add(2) as *const u32;
    unsafe { q.offset_from(p) }
}

// expect: ub uninit
pub fn case_copy_of_nothing_written() -> i32 {
    let mut m: std::mem::MaybeUninit<i32> = std::mem::MaybeUninit::uninit();
    let mut x: i32 = 5;
    unsafe {
        ptr::copy_nonoverlapping(m.as_mut_ptr(), &raw mut x, 1);
    }
    x
}
