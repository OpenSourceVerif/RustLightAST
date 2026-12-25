// 106. Borrowing & Lifetime / Lifetime / Lifetime Annotation: fn longest<'a>(a: &'a str, b: &'a str) -> &'a str
// part: str

fn longest<'a>(a: &'a str, b: &'a str) -> &'a str {
    if a.len() > b.len() { a } else { b }
}

pub fn case_str() -> usize {
    longest("ab", "abc").len()
}
