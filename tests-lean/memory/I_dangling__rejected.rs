// I. references that would live longer than the value

fn number() -> i32 {
    5
}

fn same(r: &i32) -> &i32 {
    r
}

// expect: rejected E0597
pub fn case_inner_block() -> i32 {
    let y: i32 = 1;
    let mut r: &i32 = &y;
    let a: i32 = *r;
    {
        let x: i32 = 5;
        r = &x;
    }
    a + *r
}

// expect: rejected E0597
pub fn case_content_of_a_box() -> i32 {
    let r: &i32 = {
        let b: Box<i32> = Box::new(5);
        &*b
    };
    *r
}

// expect: rejected E0597
pub fn case_last_iteration() -> i32 {
    let y: i32 = 1;
    let mut r: &i32 = &y;
    let mut n: i32 = 0;
    while n < 5 {
        let x: i32 = n + *r;
        r = &x;
        n += 1;
    }
    n
}

fn local() -> &'static i32 {
    let x: i32 = 5;
    &x
}

// expect: rejected E0515
pub fn case_returned() -> i32 {
    *local()
}

fn through(r: &i32) -> &i32 {
    let x: i32 = *r;
    same(&x)
}

// expect: rejected E0515
pub fn case_returned_through_a_function() -> i32 {
    *through(&5)
}

// expect: rejected E0716
pub fn case_temporary() -> i32 {
    let r: &i32 = same(&number());
    *r
}
