// `addr_of!` and `addr_of_mut!` are `&raw const` and `&raw mut`, by any path to them; the
// assertions of the library by their paths.

use std::ptr;
use std::ptr::{addr_of, addr_of_mut};

struct Pair {
    a: u8,
    b: (u32, i32),
}

pub fn case_paths() -> i32 {
    let mut p = Pair { a: 1, b: (2, 3) };
    let a = std::ptr::addr_of!(p.a);
    let b = core::ptr::addr_of!(p.b);
    let x = unsafe { *a as i32 * 100 + (*b).1 };
    let c = ::std::ptr::addr_of_mut!(p.b.1);
    unsafe { *c += 10 };
    x * 100 + p.b.1
}

pub fn case_module() -> u32 {
    let mut p = Pair { a: 1, b: (2, 3) };
    unsafe {
        ptr::addr_of_mut!(p.b.0).write(40);
        ptr::addr_of!(p.b.0).read() + p.a as u32
    }
}

pub fn case_name() -> i32 {
    let mut n = 5;
    let p = addr_of_mut!(n);
    unsafe {
        *p += 1;
        *addr_of!(*p) * 2
    }
}

pub fn case_uninitialised() -> i32 {
    let mut slot = std::mem::MaybeUninit::<Pair>::uninit();
    let p = slot.as_mut_ptr();
    unsafe {
        addr_of_mut!((*p).a).write(7);
        addr_of_mut!((*p).b).write((8, 9));
        let q = slot.assume_init();
        q.a as i32 * 100 + q.b.0 as i32 * 10 + q.b.1
    }
}

static mut COUNT: i32 = 3;

pub fn case_static() -> i32 {
    let p = addr_of_mut!(COUNT);
    unsafe {
        *p += 1;
        *addr_of!(COUNT)
    }
}

pub fn case_assertions() -> i32 {
    std::assert!(true);
    core::assert_eq!(1, 1);
    std::debug_assert_ne!(1, 2, "different");
    std::matches!(Some(3), Some(n) if n > 2) as i32
}

pub fn case_assert_with_message() -> i32 {
    let n = 2;
    assert_eq!(n, 3, "three");
    n
}
