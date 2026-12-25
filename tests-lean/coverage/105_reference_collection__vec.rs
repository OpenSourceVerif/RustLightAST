// 105. Borrowing & Lifetime / Reference in Data / Reference in Collection: Vec<&str>, [&i32; 3]
// part: Vec

pub fn case_vec() -> usize {
    let s = String::from("abc");
    let v: Vec<&str> = vec![&s, "de"];
    v[0].len() * 10 + v[1].len()
}
