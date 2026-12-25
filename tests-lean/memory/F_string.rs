// F. String

pub fn case_push() -> usize {
    let mut s: String = String::new();
    s.push('a');
    s.push_str("bcd");
    s.len()
}

pub fn case_byte_of_a_slice() -> u8 {
    let mut s: String = String::from("ab");
    s.push_str("cd");
    let t: &str = &s[1..3];
    t.as_bytes()[1]
}
