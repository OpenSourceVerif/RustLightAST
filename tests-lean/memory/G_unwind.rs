// G. drops while a panic unwinds

use std::panic::catch_unwind;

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

fn fail(c: bool) -> D {
    let _e: D = D(4);
    if c {
        panic!();
    }
    D(5)
}

struct Pair {
    a: D,
    b: D,
}

pub fn case_locals() -> i32 {
    let r = catch_unwind(|| {
        let _a: D = D(1);
        let _b: D = D(2);
        panic!();
    });
    dropped() * 10 + r.is_err() as i32
}

pub fn case_caller_and_callee() -> i32 {
    let r = catch_unwind(|| {
        let _a: D = D(1);
        let _d: D = fail(true);
        log(6);
    });
    dropped() * 10 + r.is_err() as i32
}

// The first field is there already, the struct is not.
pub fn case_half_of_a_struct() -> i32 {
    let r = catch_unwind(|| {
        let _p: Pair = Pair {
            a: D(1),
            b: fail(true),
        };
    });
    dropped() * 10 + r.is_err() as i32
}

pub fn case_no_panic() -> i32 {
    let r = catch_unwind(|| {
        let _d: D = fail(false);
        7
    });
    dropped() * 10 + r.unwrap_or(0)
}
