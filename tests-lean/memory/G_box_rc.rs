// G. drops through Box, Rc and Vec

use std::rc::Rc;

static mut LOG: i32 = 0;

// Dropping D(n) writes the digit n.
struct D(i32);

impl Drop for D {
    fn drop(&mut self) {
        log(self.0);
    }
}

fn log(n: i32) {
    unsafe {
        LOG = LOG * 10 + n;
    }
}

// What was dropped so far, and starts again.
fn dropped() -> i32 {
    unsafe {
        let n: i32 = LOG;
        LOG = 0;
        n
    }
}

struct Pair {
    a: Box<D>,
    b: Rc<D>,
}

pub fn case_nested_boxes() -> i32 {
    {
        let _a: Box<Box<D>> = Box::new(Box::new(D(1)));
        let _b: Box<(D, D)> = Box::new((D(2), D(3)));
    }
    dropped()
}

pub fn case_last_owner() -> i32 {
    {
        let a: Rc<D> = Rc::new(D(1));
        let b: Rc<D> = Rc::clone(&a);
        drop(a);
        log(5);
        drop(b);
        log(6);
    }
    dropped()
}

pub fn case_rc_in_a_struct() -> i32 {
    {
        let r: Rc<D> = Rc::new(D(1));
        {
            let _p: Pair = Pair {
                a: Box::new(D(2)),
                b: Rc::clone(&r),
            };
        }
        log(5);
    }
    dropped()
}

pub fn case_move_out_of_box() -> i32 {
    {
        let b: Box<(D, D)> = Box::new((D(1), D(2)));
        let _d: D = b.1;
        log(5);
    }
    dropped()
}

pub fn case_vec() -> i32 {
    {
        let mut v: Vec<D> = Vec::new();
        v.push(D(1));
        v.push(D(2));
        v.push(D(3));
        drop(v.pop());
        log(5);
    }
    dropped()
}
