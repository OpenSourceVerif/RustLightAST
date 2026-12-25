// A. a static inside a function

fn next() -> i32 {
    static mut N: i32 = 0;
    unsafe {
        N += 1;
        N
    }
}

fn step() -> i32 {
    static mut N: i32 = 5;
    unsafe {
        N += 1;
        N
    }
}

// Each function has its own variable, which stays between the calls.
pub fn case_two_of_the_same_name() -> i32 {
    next();
    step();
    next() * 10 + step()
}
