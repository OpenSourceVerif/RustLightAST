// 015. Types / Reference & Pointer / Mutable Reference: &mut T, &mut x
// expect: rejected E0596

pub fn case_of_immutable_variable() -> i32 {
    let x = 4;
    let r = &mut x;
    *r += 1;
    x
}
