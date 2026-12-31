// References into an enum that is written as a whole: they cannot be used any more.
use std::cell::Cell;

#[repr(C, u8)]
enum E { A(u8, u8), B(u16), C(u32) }

// expect: ub alias
pub fn case_option_box() -> u32 {
    let mut o = Some(Box::new(5u32));
    let p = &raw mut o;
    unsafe {
        match &mut *p {
            Some(b) => {
                let old = std::ptr::read(b);
                *(p as *mut usize) = 0;
                let r = b as *mut Box<u32> as *mut usize;
                let zero = *r;
                *old + zero as u32
            }
            None => 0,
        }
    }
}

// expect: ub alias
pub fn case_whole_value_replaced() -> u8 {
    let mut e = E::A(5, 6);
    let p = &raw mut e;
    unsafe {
        let x = match &*p { E::A(x, _) => &raw const *x, _ => return 0 };
        *p = E::B(0x0708);
        *x
    }
}
