// 024. Types / Conversion / Deref Coercion: &String → &str, &Box<T> → &T, &Vec<T> → &[T]

fn read(r: &i32) -> i32 {
    *r
}

pub fn case_explicit() -> i32 {
    let b = Box::new(5);
    read(&*b)
}
