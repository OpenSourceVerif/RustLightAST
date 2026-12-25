// G. when temporary values are dropped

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

fn value(d: &D) -> i32 {
    d.0
}

fn last_expression() -> i32 {
    let _a: D = D(1);
    value(&D(2))
}

pub fn case_end_of_the_statement() -> i32 {
    let x: i32 = value(&D(1)) + value(&D(2));
    log(x);
    dropped()
}

// The pattern _ takes nothing, the variable _d takes the value.
pub fn case_underscore() -> i32 {
    {
        let _ = D(1);
        let _d: D = D(2);
        log(5);
    }
    dropped()
}

pub fn case_borrowed_by_let() -> i32 {
    {
        let r: &D = &D(1);
        log(5);
        log(r.0 + 5);
    }
    dropped()
}

// Since edition 2024 before the variables of the block.
pub fn case_last_expression_of_a_block() -> i32 {
    let x: i32 = last_expression();
    dropped() * 10 + x
}

pub fn case_condition_and_match() -> i32 {
    if value(&D(1)) == 1 {
        log(5);
    }
    match value(&D(2)) {
        _ => log(6),
    }
    dropped()
}
