// 103. Borrowing & Lifetime / Reference in Data / Reference Field: struct View<'a> { s: &'a str }
// part: str

struct View<'a> {
    s: &'a str,
}

pub fn case_str() -> usize {
    let v = View { s: "abcd" };
    v.s.len()
}
