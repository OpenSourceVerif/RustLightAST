// 174. Standard Library / Utility / Formatting: format!("{}-{}", a, b), {:?}, {:x}, {:>5}

pub fn case_format() -> bool {
    let (a, b) = (3, 250);
    format!("{}-{:x}|{:>5}|{:?}|{a:03}", a, b, a, "q") == "3-fa|    3|\"q\"|003"
}
