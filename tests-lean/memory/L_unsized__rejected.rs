// L. boxes of slices own their elements

// expect: rejected E0597
pub fn case_reference_in_box() -> i32 {
    let b: Box<[&i32]>;
    {
        let x = 1;
        b = Box::new([&x]);
    }
    *b[0]
}

// expect: rejected E0506
pub fn case_reference_in_array() -> i32 {
    let mut x = 1;
    let b: Box<[&i32]> = Box::new([&x]);
    x = 2;
    *b[0]
}

// expect: rejected E0382
pub fn case_moved() -> usize {
    let b: Box<[i32]> = Box::new([1, 2]);
    let c = b;
    b.len() + c.len()
}

// expect: rejected E0502
pub fn case_borrowed() -> i32 {
    let mut b: Box<[i32]> = Box::new([1, 2]);
    let r = &b[0];
    for x in b.iter_mut() {
        *x += 1;
    }
    *r
}
