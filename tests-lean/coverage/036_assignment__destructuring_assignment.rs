// 036. Expressions & Operations / Assignment / Assignment: x = 1, p.x = 2, *r = 3, a[i] = 4
// part: destructuring assignment

pub fn case_swap() -> i32 {
    let mut a = 1;
    let mut b = 2;
    (a, b) = (b, a);
    a * 10 + b
}
