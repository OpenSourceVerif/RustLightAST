// 078. Functions & Methods / Parameter & Return / By Reference: fn len(s: &str) -> usize, fn push(v: &mut Vec<i32>)
// part: str and Vec

fn length(s: &str) -> usize {
    s.len()
}

fn push(v: &mut Vec<i32>) {
    v.push(3);
}

pub fn case_vec() -> usize {
    let mut v = Vec::new();
    push(&mut v);
    push(&mut v);
    v.len() * 10 + length("abc")
}
