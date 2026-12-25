// L. `String` moves, and a `&str` borrows it

// expect: rejected E0382
pub fn case_moved() -> usize {
    let s = String::from("a");
    let t = s;
    s.len() + t.len()
}

// expect: rejected E0502
pub fn case_push_while_borrowed() -> usize {
    let mut s = String::from("a");
    let t: &str = &s;
    s.push('b');
    t.len()
}

// expect: rejected E0502
pub fn case_push_while_part_borrowed() -> usize {
    let mut s = String::from("abc");
    let t = &s[1..];
    s.push('b');
    t.len()
}

fn longest() -> &'static str {
    "longest"
}

// expect: rejected E0597
pub fn case_dangling() -> usize {
    let mut r = longest();
    {
        let s = String::from("a");
        if s.len() > 5 {
            r = &s;
        }
    }
    r.len()
}

// expect: rejected E0277
pub fn case_index() -> u8 {
    let s = String::from("a");
    s[0]
}

// expect: rejected E0604
pub fn case_cast() -> bool {
    let n: u32 = 97;
    n as char == 'a'
}

// expect: rejected E0308
pub fn case_literal() -> usize {
    let s: String = "a";
    s.len()
}
