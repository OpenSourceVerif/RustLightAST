// L. `ref` and `ref mut` borrow

// expect: rejected E0596
pub fn case_ref_mut_of_immutable() {
    let v = Some(3);
    if let Some(ref mut x) = v {
        *x += 1;
    }
}

// expect: rejected E0596
pub fn case_ref_mut_behind_shared() {
    let v = &(1, 2);
    let (ref mut a, _) = *v;
    *a += 1;
}

// expect: rejected E0505
pub fn case_move_while_borrowed() -> u32 {
    let v = Some(Box::new(3));
    match v {
        Some(ref x) => {
            drop(v);
            **x
        }
        None => 0,
    }
}

// expect: rejected E0506
pub fn case_assign_while_borrowed() -> u32 {
    let mut v = Some(3);
    if let Some(ref x) = v {
        v = None;
        return *x;
    }
    0
}

// expect: rejected E0499
pub fn case_ref_mut_twice() -> u32 {
    let mut v = (1, 2);
    let (ref mut a, _) = v;
    let (ref mut b, _) = v;
    *a += 1;
    *b
}

// expect: rejected E0502
pub fn case_ref_and_ref_mut() -> u32 {
    let mut v = (1, 2);
    let (ref a, _) = v;
    let (ref mut b, _) = v;
    *b += 1;
    *a
}

// expect: rejected E0515
pub fn case_return_ref() -> &'static u32 {
    let v = Some(Box::new(1));
    match v {
        Some(ref x) => &**x,
        None => &0,
    }
}

// expect: rejected E0793
pub fn case_ref_to_packed_field() -> u32 {
    #[repr(packed)]
    struct P {
        a: u8,
        b: u32,
    }
    let P { ref b, .. } = P { a: 1, b: 2 };
    *b
}

// expect: rejected E0506
pub fn case_closure_with_ref() -> u32 {
    let mut x = Some(1);
    let f = || match x {
        Some(ref a) => *a,
        None => 0,
    };
    x = None;
    f()
}
