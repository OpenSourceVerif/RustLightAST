// 010. Types / Compound / str: "hello", &str

fn pass(s: &str) -> &str {
    s
}

pub fn case_value() -> u8 {
    let s: &str = "hello";
    let t = pass(s);
    let u = t;
    1
}
