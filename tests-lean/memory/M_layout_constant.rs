// M. sizes as constants

struct Three {
    a: u8,
    b: u32,
    c: u8,
}

const SIZE: usize = size_of::<Three>() + align_of::<u16>();
static WORDS: usize = size_of::<Vec<u8>>() / size_of::<usize>();

pub fn case_constant() -> usize {
    SIZE
}

pub fn case_static() -> usize {
    WORDS
}
