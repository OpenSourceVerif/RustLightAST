// 008. Types / Compound / Array: [i32; 3], [1, 2, 3], [0; 8], a[i]

fn total(a: [i32; 3]) -> i32 {
    a[0] + a[1] + a[2]
}

pub fn case_index() -> i32 {
    let mut a: [i32; 3] = [1, 2, 3];
    let i = 1usize;
    a[i] = 20;
    total(a)
}

pub fn case_nested() -> u8 {
    let a = [[1u8, 2], [3, 4]];
    a[1][0]
}
