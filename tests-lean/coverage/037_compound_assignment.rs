// 037. Expressions & Operations / Assignment / Compound Assignment: x += 1, x <<= 2, x ^= m

pub fn case_all() -> u32 {
    let mut x = 7u32;
    x += 1;
    x <<= 2;
    x ^= 5;
    x -= 1;
    x *= 3;
    x /= 2;
    x %= 40;
    x |= 64;
    x &= 0x7e;
    x >>= 1;
    x
}

pub fn case_overflow() -> u8 {
    let mut x = 0u8;
    x -= 1;
    x
}
