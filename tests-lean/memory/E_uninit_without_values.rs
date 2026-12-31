// `MaybeUninit` of a type without values.
use std::mem::{self, MaybeUninit};

pub enum Never {}

pub fn case_uninit() -> u32 {
    let y: MaybeUninit<Never> = MaybeUninit::uninit();
    mem::size_of_val(&y) as u32
}
