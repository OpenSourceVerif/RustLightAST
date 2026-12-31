// A function pointer to nothing is called.
use std::mem;

// expect: ub null
pub fn case_number_called() -> u32 {
    let x: usize = 64;
    unsafe {
        let g: fn(u32) -> u32 = mem::transmute::<usize, fn(u32) -> u32>(x);
        g(1)
    }
}
