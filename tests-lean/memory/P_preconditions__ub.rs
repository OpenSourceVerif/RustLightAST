// Functions of the library that are called although what they ask for does not hold
use std::alloc::Layout;

// expect: ub other
pub fn case_set_len_beyond_the_capacity() -> u32 {
    let mut v: Vec<u32> = Vec::with_capacity(2);
    v.push(1);
    unsafe { v.set_len(3) };
    v.len() as u32
}

// expect: ub other
pub fn case_layout_with_alignment_three() -> u32 {
    let a: usize = 3;
    unsafe {
        let _l: Layout = Layout::from_size_align_unchecked(8, a);
        1
    }
}
