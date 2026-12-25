// G. drops of values that move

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
    a: D,
    b: D,
}

fn take(_d: D) {}

fn maybe(c: bool) {
    let a: D = D(1);
    if c {
        take(a);
    }
    log(5);
}

pub fn case_in_one_branch() -> i32 {
    maybe(true);
    maybe(false);
    dropped()
}

// The new value is made before the old one is dropped.
pub fn case_assignment() -> i32 {
    {
        let mut a: D = D(1);
        log(a.0 + 5);
        a = D(2);
        log(5);
    }
    dropped()
}

pub fn case_assignment_after_move() -> i32 {
    {
        let mut a: D = D(1);
        let _b: D = a;
        a = D(2);
        log(a.0 + 5);
    }
    dropped()
}

pub fn case_one_field() -> i32 {
    {
        let p: Pair = Pair { a: D(1), b: D(2) };
        let _c: D = D(3);
        let _a: D = p.a;
        log(5);
    }
    dropped()
}

pub fn case_drop_and_forget() -> i32 {
    {
        let a: D = D(1);
        let b: D = D(2);
        let _c: D = D(3);
        drop(b);
        std::mem::forget(a);
        log(5);
    }
    dropped()
}
