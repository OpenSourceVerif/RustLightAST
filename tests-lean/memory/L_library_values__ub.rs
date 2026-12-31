// L. Numbers that are no characters, owners of values that are not there

use std::rc::Rc;

// expect: ub invalid
pub fn case_character() -> u32 {
    let c = unsafe { char::from_u32_unchecked(0xdfff) };
    c as u32
}

// expect: ub uninit
pub fn case_rc() -> i32 {
    let r = Rc::<i32>::new_uninit();
    let r: Rc<i32> = unsafe { r.assume_init() };
    *r
}

// expect: ub uninit
pub fn case_box_slice() -> i32 {
    let mut b = Box::<[i32]>::new_uninit_slice(2);
    b[0].write(1);
    let b = unsafe { b.assume_init() };
    b[0] + b[1]
}
