// 040. Expressions & Operations / Construction / Array: [1, 2, 3], [0; 8]
// part: repeat expression

const N: usize = 4;

pub fn case_repeat() -> i32 {
    let a = [3; N];
    a[0] + a[3]
}
