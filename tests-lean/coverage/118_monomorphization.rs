// 118. Generics / Instantiation / Monomorphization: one copy per instantiation: id::<i32>, id::<bool>

fn twice<T: Clone>(x: T) -> (T, T) {
    (x.clone(), x)
}

pub fn case_copies() -> i32 {
    let a = twice(3);
    let b = twice(Box::new(4));
    let c = twice(twice(true));
    if c.1.0 {
        a.0 * 100 + *b.0 * 10 + *b.1
    } else {
        0
    }
}
