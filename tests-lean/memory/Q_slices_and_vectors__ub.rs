// The same functions, called where they are undefined.
use std::mem::{self, MaybeUninit};

// expect: ub uninit
pub fn case_only_a_part_was_written() -> u32 {
    let mut b = [const { MaybeUninit::<u32>::uninit() }; 3];
    b[..2].write_copy_of_slice(&[1, 2]);
    unsafe { b.assume_init_ref()[2] }
}

// expect: ub null
pub fn case_zeroed_reference() -> u32 {
    let b = Box::<&u32>::new_zeroed();
    unsafe { let r = b.assume_init(); **r }
}

// expect: ub other
pub fn case_negative_distance_in_bytes() -> usize {
    let a = [1u64, 2, 3];
    let p = &raw const a[0];
    unsafe { p.byte_offset_from_unsigned(&raw const a[2]) }
}

// expect: ub alias
pub fn case_other_pointer_while_draining() -> u32 {
    let mut v = vec![1u32, 2, 3];
    let p = v.as_mut_ptr();
    let mut i = v.drain(..2);
    unsafe { *p.add(1) = 7; }
    i.next();
    i.next().unwrap()
}
