// 187. Module & Global / Global Item / Constant: const N: usize = 10;
// part: in a type

const N: usize = 2;

pub fn case_in_type() -> i32 {
    let a: [i32; N] = [4, 5];
    a[N - 1]
}
