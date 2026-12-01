pub fn abs(x: i32) -> i32 {
    if x < 0 { -x } else { x }
}

pub fn max_u32(x: u32, y: u32) -> u32 {
    if x >= y { x } else { y }
}

pub fn fib(n: u32) -> u32 {
    if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
}

pub fn fact(n: u32) -> u32 {
    if n == 0 { 1 } else { n * fact(n - 1) }
}

pub fn checked_add(x: u8, y: u8) -> u8 {
    x + y
}

pub fn short_circuit(enabled: bool, divisor: u32) -> bool {
    enabled && 1 / divisor > 0
}
