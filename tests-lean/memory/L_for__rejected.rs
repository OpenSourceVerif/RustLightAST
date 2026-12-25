// L. `for` borrows or moves the collection for the whole loop

// expect: rejected E0499
pub fn case_push_while_mutable() -> i32 {
    let mut v = vec![1, 2];
    for x in &mut v {
        *x += 1;
        v.push(3);
    }
    v[0]
}

// expect: rejected E0502
pub fn case_push_while_shared() -> i32 {
    let mut v = vec![1, 2];
    for x in &v {
        v.push(*x);
    }
    v[0]
}

// expect: rejected E0502
pub fn case_push_while_iter() -> i32 {
    let mut v = vec![1, 2];
    for x in v.iter() {
        v.push(*x);
    }
    v[0]
}

// expect: rejected E0506
pub fn case_assign_element() -> i32 {
    let mut a = [1, 2];
    for x in &a {
        a[0] = *x;
    }
    a[0]
}

// expect: rejected E0382
pub fn case_vector_after_loop() -> usize {
    let v = vec![1, 2];
    for _ in v {}
    v.len()
}

// expect: rejected E0382
pub fn case_reference_after_loop() -> usize {
    let mut v = vec![1, 2];
    let r = &mut v;
    for x in r {
        *x += 1;
    }
    r.len()
}

// expect: rejected E0382
pub fn case_boxes_after_loop() -> i32 {
    let a = [Box::new(1), Box::new(2)];
    for b in a {
        drop(b);
    }
    *a[0]
}

// expect: rejected E0382
pub fn case_moved_in_loop() -> i32 {
    let b = Box::new(1);
    let mut n = 0;
    for _ in &[1, 2] {
        let c = b;
        n += *c;
    }
    n
}

// expect: rejected E0507
pub fn case_move_out_of_element() -> i32 {
    let v = vec![Box::new(1), Box::new(2)];
    let mut n = 0;
    for b in &v {
        let c = *b;
        n += *c;
    }
    n
}

// expect: rejected E0507
pub fn case_vector_in_rc() -> i32 {
    let v = std::rc::Rc::new(vec![1, 2]);
    let mut n = 0;
    for x in *v {
        n += x;
    }
    n
}

// expect: rejected E0597
pub fn case_element_outlives() -> i32 {
    let mut r = &0;
    {
        let v = vec![1, 2];
        for x in &v {
            r = x;
        }
    }
    *r
}

// expect: rejected E0596
pub fn case_not_mutable() -> i32 {
    let v = vec![1, 2];
    for x in &mut v {
        *x += 1;
    }
    v[0]
}

// expect: rejected E0594
pub fn case_write_through_shared() -> i32 {
    let v = vec![1, 2];
    for x in &v {
        *x = 1;
    }
    v[0]
}

// expect: rejected E0277
pub fn case_integer() -> i32 {
    for _ in 5 {}
    1
}

struct S;

// expect: rejected E0277
pub fn case_struct() -> i32 {
    for _ in S {}
    1
}

// expect: rejected E0308
pub fn case_body_with_value() -> i32 {
    for _ in [1, 2] {
        5
    }
    1
}

// expect: rejected E0308
pub fn case_element_type() -> i32 {
    let mut n = 0i32;
    for x in [1u8, 2] {
        n = x;
    }
    n
}

// expect: rejected E0505
pub fn case_drop_before_loop() -> i32 {
    let v = vec![1, 2];
    let it = v.iter();
    drop(v);
    let mut n = 0;
    for x in it {
        n += *x;
    }
    n
}

// expect: rejected E0499
pub fn case_two_elements() -> i32 {
    let mut v = vec![1, 2];
    let mut it = v.iter_mut();
    let a = it.next().unwrap();
    v[0] = 5;
    *a = 1;
    v[0]
}
