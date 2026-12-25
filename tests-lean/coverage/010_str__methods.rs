// 010. Types / Compound / str: "hello", &str
// part: methods

pub fn case_length() -> usize {
    "héllo".len()
}

pub fn case_bytes() -> u8 {
    "hello".as_bytes()[1]
}

pub fn case_equal() -> bool {
    let s = "ab";
    s == "ab"
}
