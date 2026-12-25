// H. what an Rc does not allow

use std::rc::Rc;

struct P {
    x: i32,
    b: Box<i32>,
}

// expect: rejected E0594
pub fn case_assign() -> i32 {
    let mut a: Rc<i32> = Rc::new(5);
    *a = 6;
    *a
}

// expect: rejected E0596
pub fn case_borrow_mutably() -> i32 {
    let mut a: Rc<P> = Rc::new(P {
        x: 5,
        b: Box::new(6),
    });
    let r: &mut i32 = &mut a.x;
    *r = 7;
    *a.b
}

// expect: rejected E0507
pub fn case_move_out() -> i32 {
    let a: Rc<P> = Rc::new(P {
        x: 5,
        b: Box::new(6),
    });
    let b: Box<i32> = a.b;
    *b + a.x
}
