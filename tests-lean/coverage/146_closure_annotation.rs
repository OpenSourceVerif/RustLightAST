// 146. Closures / Closure as Value / Type Annotation: |x: i32| -> i32 { x + 1 }

pub fn case_annotated() -> i32 {
    let f = |x: i32| -> i32 { x + 1 };
    f(4)
}

pub fn case_inferred() -> bool {
    let f = |x, y| x < y;
    f(1u8, 2)
}
