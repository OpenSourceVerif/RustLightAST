// K. names of the library that a program has for itself

mod own {
    pub struct Cell {
        pub x: i32,
    }
    impl Cell {
        pub fn new(x: i32) -> Cell {
            Cell { x: x * 2 }
        }
        pub fn get(&self) -> i32 {
            self.x + 1
        }
    }
    pub fn drop(x: i32) -> i32 {
        x + 100
    }
    pub fn swap(a: &mut i32, b: &mut i32) {
        *a = 1;
        *b = 2;
    }
    pub enum Option {
        Some(i32),
        None,
    }
    pub trait Clone {
        fn copy_of(&self) -> i32;
    }
    impl Clone for i32 {
        fn copy_of(&self) -> i32 {
            *self + 7
        }
    }
}

mod user {
    use super::own::*;

    pub fn cell() -> i32 {
        Cell::new(4).get()
    }
    pub fn option(n: i32) -> i32 {
        let o = if n > 0 { Option::Some(n) } else { Option::None };
        match o {
            Option::Some(x) => x,
            Option::None => -1,
        }
    }
}

mod named {
    use super::own::{Clone, drop, swap};

    pub fn all() -> i32 {
        let mut a = 5;
        let mut b = 6;
        swap(&mut a, &mut b);
        a * 1000 + b * 100 + drop(3).copy_of()
    }
}

pub fn case_glob() -> i32 {
    user::cell() * 100 + user::option(3) * 10 + user::option(0)
}

pub fn case_by_name() -> i32 {
    named::all()
}

mod library {
    use std::cell::Cell as C;
    use std::mem;
    use std::ptr::{self, NonNull};

    pub fn all() -> i32 {
        let c = C::new(1);
        c.set(c.get() + 1);
        let mut a = 5;
        let mut b = 6;
        mem::swap(&mut a, &mut b);
        let p = ptr::null::<i32>();
        let q = NonNull::from(&mut a);
        unsafe { if p.is_null() { *q.as_ptr() * 100 + b * 10 + c.get() } else { 0 } }
    }
}

pub fn case_library() -> i32 {
    library::all()
}

#[derive(Clone, Copy, PartialEq)]
enum Side {
    Left,
    Right,
}

use Side::{Left, Right};

fn turn(s: Side) -> Side {
    match s {
        Left => Right,
        Right => Left,
    }
}

pub fn case_variants() -> i32 {
    match (turn(Left), turn(turn(Left))) {
        (Right, Left) => 1,
        _ => 0,
    }
}

fn local() -> i32 {
    static mut N: i32 = 0;
    const STEP: i32 = 3;
    fn twice(x: i32) -> i32 {
        const STEP: i32 = 2;
        x * STEP
    }
    unsafe {
        N += STEP;
        twice(N)
    }
}

pub fn case_items_of_a_function() -> i32 {
    local();
    static N: [i32; LEN] = [7; LEN];
    const LEN: usize = 2 + 1;
    local() * 10 + N[LEN - 1]
}

pub fn case_shadowing() -> i32 {
    let some = 4;
    let len = |x: i32| x + some;
    let drop = |x: i32| len(x) * 2;
    drop(1)
}
