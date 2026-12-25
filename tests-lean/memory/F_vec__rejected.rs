// F. borrows of a Vec

// The push may move the elements.
// expect: rejected E0502
pub fn case_push_while_borrowed() -> i32 {
    let mut v: Vec<i32> = Vec::new();
    v.push(1);
    let r: &i32 = &v[0];
    v.push(2);
    *r
}

// expect: rejected E0499
pub fn case_two_elements() -> i32 {
    let mut v: Vec<i32> = Vec::new();
    v.push(1);
    v.push(2);
    let a: &mut i32 = &mut v[0];
    let b: &mut i32 = &mut v[1];
    *a = 3;
    *b = 4;
    v[0]
}

// expect: rejected E0505
pub fn case_dropped_while_borrowed() -> i32 {
    let mut v: Vec<i32> = Vec::new();
    v.push(1);
    let r: &i32 = &v[0];
    drop(v);
    *r
}

// expect: rejected E0507
pub fn case_move_out_of_index() -> i32 {
    let mut v: Vec<Box<i32>> = Vec::new();
    v.push(Box::new(1));
    let b: Box<i32> = v[0];
    *b
}
