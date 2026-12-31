// C. Pointers that are only an address

use std::ptr;

// expect: ub align
pub fn case_number_not_aligned() -> usize {
    let p: *const [u64; 0] = ptr::without_provenance(4);
    unsafe { (&*p).len() }
}

// expect: ub null
pub fn case_null_reference() -> bool {
    let p: *const () = ptr::null();
    unsafe { let r: &() = &*p; *r; true }
}

// expect: ub null
pub fn case_null_slice_read() -> i32 {
    let p: *const [i32] = ptr::slice_from_raw_parts(ptr::null::<i32>(), 3);
    unsafe { (&*p)[0] }
}

// `Box` and `Vec` allocate nothing for values without bytes.

// expect: ub null
pub fn case_box() -> u8 {
    let p: *mut () = Box::into_raw(Box::new(()));
    unsafe { *(p as *mut u8) }
}

// expect: ub null
pub fn case_vec_of_units() -> u8 {
    let mut v: Vec<()> = vec![()];
    unsafe { *(v.as_mut_ptr() as *mut u8) }
}

// expect: ub null
pub fn case_empty_vec() -> u8 {
    let mut v: Vec<u8> = Vec::new();
    unsafe { *v.as_mut_ptr() }
}
