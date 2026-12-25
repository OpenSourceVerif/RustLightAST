// 102. Borrowing & Lifetime / Borrow Rule / Two-Phase Borrow: v.push(v.len());

pub fn case_push_length() -> usize {
    let mut v = vec![7, 8];
    v.push(v.len());
    v[2]
}
