// 036. Expressions & Operations / Assignment / Assignment: x = 1, p.x = 2, *r = 3, a[i] = 4
// expect: rejected E0384

pub fn case_immutable_variable() -> i32 {
    let x = 1;
    let y = x;
    x = 2;
    x + y
}
