// A reference to the content of a variant ends with a write to the whole enum.
use std::ptr;

#[repr(u8)]
pub enum F { A(u8), B(u32) }

pub enum Z { A(()), B(i32) }

// expect: ub uninit
pub fn case_wrong_type() -> u32 {
    let mut x: F = F::B(1);
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe {
        let q: *mut u32 = p.add(4) as *mut u32;
        x = F::A(5);
        *q
    }
}

// expect: ub alias
pub fn case_reference_after_the_write() -> i32 {
    let mut x: Z = Z::B(1);
    let p: *mut Z = &raw mut x;
    unsafe {
        let r: &i32 = match &*p { Z::B(n) => n, _ => &0 };
        *p = Z::A(());
        *r
    }
}

// expect: ub alias
pub fn case_pointer_of_a_match() -> u8 {
    let mut x: Option<u32> = Some(1);
    let q: *mut u32 = match &mut x { Some(r) => r, None => ptr::null_mut() };
    x = None;
    unsafe { *q = 7; *q as u8 }
}
