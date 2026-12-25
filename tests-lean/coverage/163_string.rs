// 163. Standard Library / Collection / String: String::new(), String::from("hi"), s.push_str("!"), s.len(), s.as_str()

pub fn case_build() -> usize {
    let mut s = String::new();
    s.push_str("hi");
    s.push('!');
    s.len()
}

pub fn case_equal() -> bool {
    let mut s = String::from("hi");
    s += " you";
    s.as_str() == "hi you"
}
