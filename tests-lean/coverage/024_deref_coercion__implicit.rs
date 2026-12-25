// 024. Types / Conversion / Deref Coercion: &String → &str, &Box<T> → &T, &Vec<T> → &[T]
// part: implicit

fn read(r: &i32) -> i32 {
    *r
}

pub fn case_box() -> i32 {
    let b = Box::new(5);
    read(&b)
}
