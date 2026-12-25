// 077. Functions & Methods / Parameter & Return / By Value: fn f(x: i32), fn take(s: String)
// part: String

fn take(s: String) -> usize {
    s.len()
}

pub fn case_string() -> usize {
    let s = String::from("abc");
    take(s)
}
