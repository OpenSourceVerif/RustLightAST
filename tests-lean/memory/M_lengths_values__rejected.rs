// M. Lengths of arrays that have no value

use std::mem::size_of;

// expect: rejected E0080
pub fn case_overflow() -> usize {
    [0u8; size_of::<u32>() - 5].len()
}

// expect: rejected E0080
pub fn case_overflow_of_a_constant() -> usize {
    const N: usize = usize::MAX * 2;
    let _a: [u8; N];
    1
}

// expect: rejected E0080
pub fn case_overflow_of_a_byte() -> usize {
    const SMALL: u8 = 200;
    const N: usize = (SMALL + 100) as usize;
    let _a: [u8; N];
    1
}

// expect: rejected E0080
pub fn case_division_by_zero() -> usize {
    [0u8; 4 / (size_of::<u8>() - 1)].len()
}
