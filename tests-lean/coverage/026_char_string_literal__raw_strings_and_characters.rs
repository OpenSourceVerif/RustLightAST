// 026. Expressions & Operations / Literal / Char & String: 'a', "hi", b'a', b"hi", r"raw", "\n"
// part: raw strings and characters

pub fn case_raw() -> usize {
    r"a\n".len() + r#"""#.len()
}

pub fn case_char() -> u32 {
    '\u{41}' as u32
}
