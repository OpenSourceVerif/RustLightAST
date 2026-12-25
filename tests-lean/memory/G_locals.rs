// G. order in which locals are dropped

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

fn parameters(_a: D, _b: D) {
    let _c: D = D(3);
}

fn early(c: bool) {
    let _a: D = D(1);
    if c {
        let _b: D = D(2);
        return;
    }
    let _c: D = D(3);
}

pub fn case_last_first() -> i32 {
    {
        let _a: D = D(1);
        let _b: D = D(2);
        let _c: D = D(3);
    }
    dropped()
}

// A new variable of the same name does not drop the old value.
pub fn case_same_name() -> i32 {
    {
        let _a: D = D(1);
        let _a: D = D(2);
        log(5);
    }
    dropped()
}

pub fn case_parameters() -> i32 {
    parameters(D(1), D(2));
    dropped()
}

pub fn case_early_return() -> i32 {
    early(true);
    let a: i32 = dropped();
    early(false);
    a * 100 + dropped()
}

pub fn case_break_and_continue() -> i32 {
    let mut i: i32 = 0;
    while i < 5 {
        i += 1;
        let _a: D = D(i);
        if i == 1 {
            continue;
        }
        let _b: D = D(7);
        if i == 3 {
            break;
        }
        log(5);
    }
    dropped()
}
