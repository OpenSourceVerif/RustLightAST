// 189. Module & Global / Global Item / Mutable Static: static mut COUNTER: i32 = 0; (accessed in unsafe)

static mut COUNTER: i32 = 0;

pub fn case_counter() -> i32 {
    unsafe {
        COUNTER = 5;
        COUNTER += 1;
        COUNTER
    }
}
