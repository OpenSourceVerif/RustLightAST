// B. sub-slices with all forms of ranges

fn sum(s: &[i32]) -> i32 {
    let mut i: usize = 0;
    let mut n: i32 = 0;
    while i < s.len() {
        n = n * 10 + s[i];
        i += 1;
    }
    n
}

pub fn case_open_ends() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    sum(&a[2..]) * 100 + sum(&a[..2])
}

pub fn case_inclusive() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    sum(&a[1..=2]) * 100 + sum(&a[..=1])
}

pub fn case_ends_from_expressions() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    let i: usize = 1;
    sum(&a[i..i + 2])
}

// The start may be the length.
pub fn case_empty() -> usize {
    let a: [i32; 4] = [1, 2, 3, 4];
    let s: &[i32] = &a[4..];
    let t: &[i32] = &a[2..2];
    s.len() + t.len()
}
