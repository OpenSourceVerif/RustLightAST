// 173. Standard Library / Utility / Integer Method: x.wrapping_add(y), x.checked_add(y), x.abs(), x.pow(2), i32::MAX

pub fn case_wrapping() -> u8 {
    250u8.wrapping_add(10)
}

pub fn case_checked() -> bool {
    250u8.checked_add(10).is_none() && 250u8.checked_add(5) == Some(255)
}

pub fn case_abs_pow() -> i32 {
    let x = -7i32;
    x.abs() * 1000 + x.pow(2)
}

pub fn case_max() -> i32 {
    i32::MAX
}
