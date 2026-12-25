// I. moves

struct P {
    a: Box<i32>,
    b: Box<i32>,
}

fn take(a: Box<i32>) -> i32 {
    *a
}

// expect: rejected E0382
pub fn case_read_after_move() -> i32 {
    let a: Box<i32> = Box::new(5);
    let b: Box<i32> = a;
    *a + *b
}

// expect: rejected E0382
pub fn case_in_a_loop() -> i32 {
    let a: Box<i32> = Box::new(5);
    let mut n: i32 = 0;
    while n < 10 {
        n += take(a);
    }
    n
}

// expect: rejected E0382
pub fn case_in_one_branch() -> i32 {
    let a: Box<i32> = Box::new(5);
    let c: bool = false;
    if c {
        take(a);
    }
    *a
}

// expect: rejected E0382
pub fn case_whole_after_a_field() -> i32 {
    let p: P = P {
        a: Box::new(1),
        b: Box::new(2),
    };
    let a: Box<i32> = p.a;
    let q: P = p;
    *a + *q.b
}

// Without a type at s the reference moves, there is no reborrow.
// expect: rejected E0382
pub fn case_mutable_reference() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    let s = r;
    *s += 1;
    *r += 1;
    x
}

// expect: rejected E0505
pub fn case_moved_while_borrowed() -> i32 {
    let a: Box<i32> = Box::new(5);
    let r: &i32 = &*a;
    let b: Box<i32> = a;
    *r + *b
}

// expect: rejected E0507
pub fn case_out_of_a_reference() -> i32 {
    let a: Box<i32> = Box::new(5);
    let r: &Box<i32> = &a;
    let b: Box<i32> = *r;
    *b
}

// expect: rejected E0507
pub fn case_field_out_of_a_reference() -> i32 {
    let mut p: P = P {
        a: Box::new(1),
        b: Box::new(2),
    };
    let r: &mut P = &mut p;
    let a: Box<i32> = r.a;
    *a + *r.b
}
