// A `ManuallyDrop<T>` has to hold a valid `T`, as every struct does.
use std::mem::{self, ManuallyDrop, MaybeUninit};

// expect: ub invalid
pub fn case_transmute() -> u32 {
    unsafe { let _x: ManuallyDrop<bool> = mem::transmute::<u8, ManuallyDrop<bool>>(3); }
    1
}

// expect: ub uninit
pub fn case_read() -> u32 {
    let x: MaybeUninit<u32> = MaybeUninit::uninit();
    unsafe { let _y: ManuallyDrop<u32> = *(&raw const x as *const ManuallyDrop<u32>); }
    1
}

// expect: ub uninit
pub fn case_assume_init() -> u32 {
    let x: MaybeUninit<ManuallyDrop<u32>> = MaybeUninit::uninit();
    unsafe { let _y: ManuallyDrop<u32> = x.assume_init(); }
    1
}

// expect: ub invalid
pub fn case_field() -> u32 {
    let x: [u8; 2] = [1, 3];
    unsafe { let _y: (u8, ManuallyDrop<bool>) = *(&raw const x as *const (u8, ManuallyDrop<bool>)); }
    1
}

// expect: ub invalid
pub fn case_into_inner() -> bool {
    unsafe { ManuallyDrop::into_inner(mem::transmute::<u8, ManuallyDrop<bool>>(3)) }
}
