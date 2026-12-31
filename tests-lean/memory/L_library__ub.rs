// L. The same functions and undefined behavior
use std::mem::MaybeUninit;

// expect: ub uninit
pub fn case_sort_of_uninit() -> u32 {
    let mut a = [MaybeUninit::<u32>::uninit(); 3];
    a[0].write(3);
    a[1].write(1);
    let s = unsafe { &mut *(&raw mut a as *mut [u32; 3]) };
    s.sort();
    s[0]
}

// The reference to the first element ends when the slice is sorted.
// expect: ub alias
pub fn case_pointer_kept_over_a_sort() -> i32 {
    let mut v = vec![2, 1];
    let p = unsafe { &mut *v.as_mut_ptr() };
    v.sort();
    *p = 5;
    v[0]
}

// The old block is gone, since the clone needs more room.
// expect: ub dangling
pub fn case_clone_from_with_another_block() -> i32 {
    let mut v = Vec::with_capacity(1);
    v.push(1);
    let p = v.as_ptr();
    v.clone_from(&vec![1, 2, 3]);
    unsafe { *p }
}

// The elements of a vector that became an array are not the vector's.
// expect: ub dangling
pub fn case_vector_after_try_into() -> i32 {
    let v = vec![1, 2];
    let p = v.as_ptr();
    let a: [i32; 2] = v.try_into().unwrap();
    a[0] + unsafe { *p }
}
