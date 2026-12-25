// I. borrows in loops and matches

enum List {
    Nil,
    Cons(i32, Box<List>),
}

use List::{Cons, Nil};

fn three() -> List {
    Cons(1, Box::new(Cons(2, Box::new(Cons(3, Box::new(Nil))))))
}

fn digits(l: &List) -> i32 {
    let mut n: i32 = 0;
    let mut p: &List = l;
    loop {
        match p {
            Cons(x, next) => {
                n = n * 10 + *x;
                p = &**next;
            }
            Nil => {
                break;
            }
        }
    }
    n
}

pub fn case_new_borrow_in_each_iteration() -> i32 {
    let mut x: i32 = 0;
    let mut i: i32 = 0;
    while i < 4 {
        let r: &mut i32 = &mut x;
        *r += i;
        i += 1;
    }
    x
}

pub fn case_one_of_two_variables() -> i32 {
    let mut x: i32 = 1;
    let mut y: i32 = 2;
    let c: bool = x < y;
    let r: &mut i32 = if c { &mut x } else { &mut y };
    *r = 7;
    x * 10 + y
}

pub fn case_walk_along_a_list() -> i32 {
    let l: List = three();
    digits(&l)
}

// Each step reborrows from the reference before it.
pub fn case_walk_and_write() -> i32 {
    let mut l: List = three();
    let mut p: &mut List = &mut l;
    loop {
        match p {
            Cons(x, next) => {
                *x += 1;
                p = &mut **next;
            }
            Nil => {
                break;
            }
        }
    }
    digits(&l)
}

// The binding x is not used after the assignment.
pub fn case_assign_in_an_arm() -> i32 {
    let mut l: List = three();
    match &l {
        Cons(x, _) => {
            let y: i32 = *x;
            l = Cons(y + 5, Box::new(Nil));
        }
        Nil => {}
    }
    digits(&l)
}
