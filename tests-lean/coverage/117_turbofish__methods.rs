// 117. Generics / Instantiation / Turbofish: id::<i32>(5), "5".parse::<i32>()
// part: methods

pub fn case_parse() -> i32 {
    "5".parse::<i32>().unwrap()
}
