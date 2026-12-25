// 024. Types / Conversion / Deref Coercion: &String → &str, &Box<T> → &T, &Vec<T> → &[T]
// part: Vec and String

fn first(s: &[i32]) -> i32 {
    s[0]
}

fn length(s: &str) -> usize {
    s.len()
}

pub fn case_vec() -> i32 {
    let v = vec![7, 8];
    first(&v)
}

pub fn case_string() -> usize {
    let s = String::from("abc");
    length(&s)
}
