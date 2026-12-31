// M. Lengths of arrays with a wrong type

use std::mem::size_of;

const N: u32 = 3;

// expect: rejected E0308
pub fn case_other_length() -> usize {
    let a: [u8; size_of::<u32>()] = [0; 5];
    a.len()
}

// expect: rejected E0308
pub fn case_other_integer() -> usize {
    [0u8; N].len()
}

fn double(n: usize) -> usize {
    n * 2
}

// expect: rejected E0015
pub fn case_function_that_is_not_const() -> usize {
    [0u8; double(3)].len()
}
