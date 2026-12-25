// 089. Ownership & Drop / Copy & Clone / Clone: let b = a.clone(); (deep copy of Box, Vec, String)
// part: Vec and String

pub fn case_vec() -> i32 {
    let mut a = vec![1, 2];
    let b = a.clone();
    a[0] = 9;
    a[0] * 10 + b[0]
}

pub fn case_string() -> usize {
    let mut a = String::from("ab");
    let b = a.clone();
    a.push('c');
    a.len() * 10 + b.len()
}
