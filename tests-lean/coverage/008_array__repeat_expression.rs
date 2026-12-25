// 008. Types / Compound / Array: [i32; 3], [1, 2, 3], [0; 8], a[i]
// part: repeat expression

pub fn case_repeat() -> i32 {
    let mut a = [0; 8];
    a[7] = 5;
    a[0] + a[7]
}
