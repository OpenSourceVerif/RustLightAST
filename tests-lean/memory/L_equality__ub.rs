// L. `==` and `<` read what they compare

use std::mem::MaybeUninit;

// expect: ub uninit
pub fn case_all_is_read() -> bool {
    let mut a = MaybeUninit::<[u8; 2]>::uninit();
    unsafe {
        (a.as_mut_ptr() as *mut u8).write(1);
        *a.as_ptr() == [2, 2]
    }
}

// expect: ub uninit
pub fn case_order() -> bool {
    let mut a = MaybeUninit::<[u8; 2]>::uninit();
    unsafe {
        (a.as_mut_ptr() as *mut u8).write(1);
        *a.as_ptr() < [2, 2]
    }
}

// expect: ub dangling
pub fn case_freed() -> bool {
    let b = Box::into_raw(Box::new((1, 2)));
    unsafe {
        drop(Box::from_raw(b));
        *b == (1, 2)
    }
}

#[derive(PartialEq, Clone, Copy)]
enum Choice {
    Number(i32),
    Nothing,
}

// expect: ub invalid
pub fn case_no_variant() -> bool {
    let x: [u32; 2] = [7, 7];
    let p = &raw const x as *const Choice;
    unsafe { *p == Choice::Nothing && *p != Choice::Number(1) }
}
