// A. static mut variables

static mut COUNT: i32 = 10;
static mut LAST: i32 = 0;

fn next() -> i32 {
    unsafe {
        LAST = LAST + 1;
        LAST
    }
}

pub fn case_write_and_read() -> i32 {
    unsafe {
        COUNT = COUNT + 1;
        COUNT += 5;
        COUNT
    }
}

// The value stays from one call to the next.
pub fn case_counter() -> i32 {
    let a: i32 = next();
    let b: i32 = next();
    a * 10 + b
}
