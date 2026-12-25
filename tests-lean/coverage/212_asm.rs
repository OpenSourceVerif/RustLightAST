// 212. Unsafe & FFI / Inline Assembly / asm!: asm!("nop")

use std::arch::asm;

pub fn case_nop() -> i32 {
    unsafe {
        asm!("nop");
    }
    1
}
