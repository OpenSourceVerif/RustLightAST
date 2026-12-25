// 207. Unsafe & FFI / Unsafe Operation / Mutable Static Access: unsafe { COUNTER += 1; }

static mut COUNTER: u32 = 0;

fn next() -> u32 {
    unsafe {
        COUNTER += 1;
        COUNTER
    }
}

pub fn case_calls() -> u32 {
    let a = next();
    let b = next();
    b - a
}
