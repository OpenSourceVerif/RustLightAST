// M. Types whose size depends on itself

use std::mem::size_of;

// expect: rejected E0391
pub fn case_size_of_itself() -> usize {
    struct S {
        a: [u8; size_of::<S>()],
    }
    size_of::<S>()
}

// expect: rejected E0391
pub fn case_two_types() -> usize {
    struct A {
        x: [u8; size_of::<B>()],
        y: u8,
    }
    struct B {
        x: [u8; size_of::<A>()],
    }
    let b = B { x: [0; 1] };
    1
}

// expect: rejected E0391
pub fn case_through_a_constant() -> usize {
    const N: usize = size_of::<S>();
    struct S {
        a: [u8; N],
        b: [u8; N],
    }
    N
}
