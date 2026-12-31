// L. `Pin`: borrows, and writing to values that may not move

use std::marker::PhantomPinned;
use std::pin::Pin;

struct Pinned {
    n: i32,
    _pin: PhantomPinned,
}

// expect: rejected E0594
pub fn case_assigned() -> i32 {
    let mut b = Box::pin(Pinned { n: 1, _pin: PhantomPinned });
    b.n = 2;
    b.n
}

// expect: rejected E0596
pub fn case_borrowed_for_writing() -> i32 {
    let mut b = Box::pin(Pinned { n: 1, _pin: PhantomPinned });
    let r = &mut b.n;
    *r = 2;
    b.n
}

// expect: rejected E0506
pub fn case_borrowed() -> i32 {
    let mut x = 5;
    let p = Pin::new(&mut x);
    x = 4;
    *p
}

// expect: rejected E0382
pub fn case_moved() -> i32 {
    let mut x = 5;
    let p = Pin::new(&mut x);
    let q = p;
    *p
}

// expect: rejected E0499
pub fn case_two_borrows() -> i32 {
    let mut b = Box::pin(1);
    let p = b.as_mut();
    let q = b.as_mut();
    *p + *q
}

struct Text {
    a: String,
    b: i32,
}

// expect: rejected E0507
pub fn case_moved_out() -> i32 {
    let b = Box::pin(Text { a: String::new(), b: 1 });
    let t = *b;
    t.b
}

// expect: rejected E0507
pub fn case_field_moved_out() -> usize {
    let b = Box::pin(Text { a: String::new(), b: 1 });
    let a = b.a;
    a.len()
}

// expect: rejected E0502
pub fn case_two_fields() -> i32 {
    let mut x = (1, 2);
    let mut p = Pin::new(&mut x);
    let r = &mut p.0;
    let s = &p.1;
    *r = 3;
    *s
}

// expect: rejected E0596
pub fn case_not_mutable() -> i32 {
    let mut x = 1;
    let p = Pin::new(&mut x);
    *p = 3;
    x
}

// expect: rejected E0594
pub fn case_shared() -> i32 {
    let x = 1;
    let mut p = Pin::new(&x);
    *p = 4;
    x
}

fn content<'a>(p: &'a mut Pin<&mut i32>) -> &'a mut i32 {
    p.as_mut().get_mut()
}

// expect: rejected E0499
pub fn case_lifetime_of_the_content() -> i32 {
    let mut x = 1;
    let mut p = Pin::new(&mut x);
    let r = content(&mut p);
    *p = 3;
    *r
}

// expect: rejected E0597
pub fn case_dangling() -> i32 {
    let p;
    {
        let mut x = 1;
        p = Pin::new(&mut x);
    }
    *p
}
