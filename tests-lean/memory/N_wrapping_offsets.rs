// Offsets of `wrapping_add` and the like count modulo 2^64.
use std::{mem, ptr};

fn f() -> i32 { 42 }

pub fn case_number_and_pointer() -> i32 {
    unsafe {
        let buf = [0u32; 4];
        let x = buf.as_ptr() as *const u8;
        let y = x.offset(12);
        let x = (((x as usize) * 2) / 2) as *const u8;
        assert_eq!(y.offset_from(x), 12);
        1
    }
}

pub fn case_number_behind_a_pointer() -> i32 {
    unsafe {
        let buf = [0u32; 4];
        let x = buf.as_ptr() as *const u8;
        let y = x.offset(12);
        let x = (((x as usize) * 2) / 2) as *const u8;
        assert_eq!(y.offset_from_unsigned(x), 12);
        assert_eq!(x.offset_from(y), -12);
        1
    }
}

pub fn case_twice_the_largest_offset() -> i32 {
    let v = [1i16, 2];
    let x = &mut ptr::null();
    *x = v.as_ptr().wrapping_offset(1);
    *x = x.wrapping_offset(isize::MAX);
    *x = x.wrapping_offset(isize::MAX);
    *x = x.wrapping_offset(1);
    assert_eq!(unsafe { **x }, 1);
    1
}

pub fn case_function_as_a_number() -> i32 {
    unsafe {
        let p = f as fn() -> i32 as usize;
        let x = (p as *mut u32).offset(0) as usize;
        let f: fn() -> i32 = mem::transmute(x as *const ());
        f()
    }
}

pub fn case_to_the_second_element() -> i32 {
    let v = [1i16, 2];
    let x = v.as_ptr().wrapping_offset(isize::MAX);
    let x = x.wrapping_offset(isize::MAX).wrapping_offset(2);
    unsafe { *x as i32 }
}

pub fn case_all_the_way_round() -> i32 {
    let v = [1i16, 2];
    let x = v.as_ptr().wrapping_add(usize::MAX).wrapping_add(1);
    let y = v.as_ptr().wrapping_sub(usize::MAX).wrapping_sub(1);
    unsafe { (*x + *y) as i32 }
}
