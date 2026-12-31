// L. An attribute without a meaning does not change what is checked
#![allow(unused)]

unsafe fn danger() {}

#[allow(unused_mut)]
#[inline(always)]
// expect: rejected E0384
pub fn case_assigned_twice() -> i32 {
    #[allow(unused_mut)]
    let x = 1;
    #[allow(unused_assignments)]
    {
        x = 2;
    }
    x
}

#[allow(unsafe_op_in_unsafe_fn)]
// expect: rejected E0133
pub fn case_unsafe_call() {
    #[allow(unused_unsafe)]
    danger();
}

#[must_use]
// expect: rejected E0382
pub fn case_moved() -> usize {
    #[rustfmt::skip]
    let a = vec![1, 2];
    #[allow(clippy::redundant_clone)]
    drop(a);
    #[expect(unused)]
    let n = 1;
    a.len()
}

// expect: rejected E0308
pub fn case_wrong_type() -> i32 {
    #[allow(unused_variables)]
    let x: i32 = 1u8;
    0
}
