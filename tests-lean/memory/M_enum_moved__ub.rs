// An enum is moved without the bytes that its variant does not have.
use std::mem::MaybeUninit;

#[repr(C, u8)]
#[derive(Clone, Copy)]
pub enum E { A(u8), B(u32), C }

fn byte<T>(p: *const T, i: usize) -> u8 { unsafe { *(p as *const u8).add(i) } }

// expect: ub uninit
pub fn case_moved_as_enum() -> u8 {
    let mut x: MaybeUninit<E> = MaybeUninit::new(E::A(1));
    unsafe { *(x.as_mut_ptr() as *mut u8).add(6) = 9; }
    let y: E = unsafe { x.assume_init() };
    byte(&raw const y, 6)
}

// expect: ub uninit
pub fn case_padding_of_all() -> u8 {
    let x: MaybeUninit<E> = MaybeUninit::zeroed();
    byte(&raw const x, 2)
}

// expect: ub uninit
pub fn case_overwritten() -> u8 {
    let mut a: [MaybeUninit<E>; 2] = [MaybeUninit::uninit(), MaybeUninit::zeroed()];
    a[1] = MaybeUninit::new(E::C);
    byte(&raw const a, 15) + a[0].as_ptr().is_null() as u8
}
