// 026. Expressions & Operations / Literal / Char & String: 'a', "hi", b'a', b"hi", r"raw", "\n"

pub fn case_byte() -> u8 {
    b'a' + b'\n'
}

pub fn case_byte_string() -> u8 {
    let s = b"hi";
    s[0] ^ s[1]
}

pub fn case_string() -> u8 {
    let s = "hi\n";
    let t = s;
    1
}
