// 180. Macros / Attribute / Conditional Compilation: #[cfg(test)], cfg!(debug_assertions)

#[cfg(test)]
fn which() -> i32 {
    1
}

#[cfg(not(test))]
fn which() -> i32 {
    2
}

pub fn case_cfg() -> i32 {
    which()
}

pub fn case_cfg_macro() -> bool {
    cfg!(any(unix, windows)) && !cfg!(test)
}
