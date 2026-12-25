// L. `char`, and a `String` as an owner of its bytes

pub fn case_push_char() -> usize {
    let mut s = String::new();
    s.push('a');
    s.push('é');
    s.push('€');
    s.push('😀');
    let b = s.as_bytes();
    s.len() * 10000 + b[1] as usize * 10 + b[9] as usize
}

pub fn case_char() -> u32 {
    let c = 'x';
    let d: char = 121u8 as char;
    if c < d && c == 'x' && d != 'z' { c as u32 * 1000 + d as u32 } else { 0 }
}

pub fn case_escape() -> u32 {
    '\n' as u32 * 100 + '\u{41}' as u32
}

fn length(s: &str) -> usize {
    s.len()
}

pub fn case_coercion() -> usize {
    let mut s = String::from("abc");
    s.push_str("de");
    let t: &str = &s;
    length(&s) * 100 + length(t) * 10 + length(&s[3..])
}

pub fn case_clone() -> usize {
    let mut s = "ab".to_string();
    let t = s.clone();
    s.push_str(&t);
    s.push_str(&t[1..]);
    s.len() * 10 + t.len()
}

pub fn case_in_struct() -> usize {
    struct_length(Named { name: String::from("hello"), n: 1 })
}

struct Named {
    name: String,
    n: usize,
}

fn struct_length(x: Named) -> usize {
    let name = x.name;
    name.len() * 10 + x.n
}

pub fn case_part_of_literal() -> u8 {
    let s: &'static str = "hello";
    let t = &s[1..4];
    t.as_bytes()[2] + t.len() as u8
}

pub fn case_replaced() -> usize {
    let mut v = vec![String::from("a"), String::from("bc")];
    let old = std::mem::take(&mut v[1]);
    v[0].push_str(&old);
    v[0].len() * 10 + v[1].len()
}
