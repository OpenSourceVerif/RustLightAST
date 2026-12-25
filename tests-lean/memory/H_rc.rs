// H. Rc: clone and drop

use std::rc::Rc;

struct Node {
    value: i32,
    next: Rc<i32>,
}

fn count_inside(r: Rc<i32>) -> usize {
    Rc::strong_count(&r)
}

pub fn case_strong_count() -> usize {
    let a: Rc<i32> = Rc::new(5);
    let one: usize = Rc::strong_count(&a);
    let b: Rc<i32> = Rc::clone(&a);
    let _c: Rc<i32> = Rc::clone(&b);
    let three: usize = Rc::strong_count(&a);
    drop(b);
    one * 100 + three * 10 + Rc::strong_count(&a)
}

pub fn case_moved_into_function() -> usize {
    let a: Rc<i32> = Rc::new(5);
    let inside: usize = count_inside(Rc::clone(&a));
    inside * 10 + Rc::strong_count(&a)
}

pub fn case_two_nodes_share() -> i32 {
    let end: Rc<i32> = Rc::new(5);
    let a: Node = Node {
        value: 1,
        next: Rc::clone(&end),
    };
    let b: Node = Node {
        value: 2,
        next: end,
    };
    a.value * 100 + b.value * 10 + Rc::strong_count(&a.next) as i32 + *b.next
}

pub fn case_ptr_eq() -> bool {
    let a: Rc<i32> = Rc::new(5);
    let b: Rc<i32> = Rc::clone(&a);
    let c: Rc<i32> = Rc::new(5);
    Rc::ptr_eq(&a, &b) && !Rc::ptr_eq(&a, &c)
}
