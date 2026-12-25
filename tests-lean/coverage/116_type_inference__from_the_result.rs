// 116. Generics / Instantiation / Type Inference: let v = id(5); (T = i32)
// part: from the result

pub fn case_result() -> i32 {
    let v: Vec<i32> = (0..4).collect();
    v[3]
}
