// 009. Types / Compound / Slice: [i32], &a[1..3], &mut a[..]

fn second(s: &[i32]) -> i32 {
    s[1]
}

fn set(s: &mut [i32]) {
    s[2] = 9;
}

pub fn case_whole_array() -> i32 {
    let mut a = [1, 2, 3];
    set(&mut a);
    second(&a) * 10 + a[2]
}

pub fn case_out_of_bounds() -> i32 {
    let a = [1];
    second(&a)
}
