// `reverse` moves values, not bytes
#[repr(C)]
#[derive(Clone, Copy)]
pub struct P { a: u8, b: u16 }

// expect: ub uninit
pub fn case_reverse() -> u8 {
    let mut v: Vec<P> = vec![P { a: 1, b: 2 }, P { a: 3, b: 4 }];
    unsafe {
        *(v.as_mut_ptr() as *mut u8).add(5) = 7;
        v.reverse();
        *(v.as_ptr() as *const u8).add(1)
    }
}
