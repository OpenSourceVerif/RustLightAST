// M. sizes as the length of an array

struct Three {
    a: u8,
    b: u32,
    c: u8,
}

const SIZE: usize = size_of::<Three>() + align_of::<u16>();

pub fn case_length_of_an_array() -> usize {
    let a: [u8; size_of::<u64>()] = [1; size_of::<u64>()];
    a.len()
}

pub fn case_length_from_a_constant() -> usize {
    let a: [u16; SIZE] = [1; SIZE];
    size_of_val(&a)
}
