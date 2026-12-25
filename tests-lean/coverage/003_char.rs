// 003. Types / Primitive / Char: 'a', '😀'

pub fn case_ascii() -> u32 {
    let c = 'a';
    c as u32
}

pub fn case_unicode() -> u32 {
    let c: char = '😀';
    c as u32
}

pub fn case_compare() -> bool {
    'a' < 'b'
}
