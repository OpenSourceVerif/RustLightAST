// 040. Expressions & Operations / Construction / Array: [1, 2, 3], [0; 8]

pub fn case_elements() -> i32 {
    let x = 4;
    let a = [x, x + 1, 2 * x];
    a[2] * 100 + a[1] * 10 + a[0]
}
