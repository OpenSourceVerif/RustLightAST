// D. Cell

use std::cell::Cell;
use std::rc::Rc;

struct Counter {
    n: Cell<i32>,
    step: i32,
}

fn bump(c: &Counter) {
    c.n.set(c.n.get() + c.step);
}

fn add(a: &Cell<i32>, b: &Cell<i32>) {
    a.set(a.get() + 1);
    b.set(b.get() + 1);
}

pub fn case_two_references() -> i32 {
    let c: Cell<i32> = Cell::new(1);
    let r: &Cell<i32> = &c;
    let s: &Cell<i32> = &c;
    r.set(2);
    let x: i32 = s.get();
    s.set(3);
    x * 10 + r.get()
}

// Both parameters may be the same cell.
pub fn case_same_cell_twice() -> i32 {
    let c: Cell<i32> = Cell::new(1);
    add(&c, &c);
    c.get()
}

pub fn case_field() -> i32 {
    let c: Counter = Counter {
        n: Cell::new(1),
        step: 3,
    };
    bump(&c);
    bump(&c);
    c.n.get()
}

pub fn case_replace() -> i32 {
    let c: Cell<i32> = Cell::new(1);
    let old: i32 = c.replace(2);
    old * 10 + c.get()
}

pub fn case_get_mut_and_into_inner() -> i32 {
    let mut c: Cell<i32> = Cell::new(1);
    *c.get_mut() += 4;
    c.into_inner()
}

pub fn case_two_owners_of_an_rc() -> i32 {
    let a: Rc<Cell<i32>> = Rc::new(Cell::new(1));
    let b: Rc<Cell<i32>> = Rc::clone(&a);
    a.set(2);
    let x: i32 = b.get();
    b.set(3);
    x * 10 + a.get()
}
