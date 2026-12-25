// B. sub-slices: writes, and sub-slices of slices

fn fill(s: &mut [i32], x: i32) {
    let mut i: usize = 0;
    while i < s.len() {
        s[i] = x;
        i += 1;
    }
}

fn fill_tail(s: &mut [i32], x: i32) {
    fill(&mut s[1..], x);
    s[0] += 1;
}

pub fn case_seen_through_the_array() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let s: &mut [i32] = &mut a[1..3];
    s[0] = 7;
    s[1] += 5;
    a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3]
}

pub fn case_part_of_a_parameter() -> i32 {
    let mut a: [i32; 3] = [1, 2, 3];
    fill_tail(&mut a, 7);
    a[0] * 100 + a[1] * 10 + a[2]
}

pub fn case_reference_to_an_element() -> i32 {
    let mut a: [i32; 3] = [1, 2, 3];
    let s: &mut [i32] = &mut a[1..];
    let r: &mut i32 = &mut s[1];
    *r = 8;
    s[0] = 6;
    a[1] * 10 + a[2]
}

fn middle(s: &[i32]) -> &[i32] {
    &s[1..s.len() - 1]
}

fn sum(s: &[i32]) -> i32 {
    if s.len() == 0 { 0 } else { s[0] + sum(&s[1..]) }
}

pub fn case_offsets_add_up() -> i32 {
    let a: [i32; 5] = [1, 2, 3, 4, 5];
    let s: &[i32] = &a[1..];
    let t: &[i32] = &s[2..4];
    t[0] * 10 + t[1]
}

pub fn case_recursion() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    sum(&a)
}

pub fn case_returned() -> i32 {
    let a: [i32; 5] = [1, 2, 3, 4, 5];
    let s: &[i32] = middle(middle(&a));
    s[0]
}

pub fn case_row() -> i32 {
    let a: [[i32; 3]; 2] = [[1, 2, 3], [4, 5, 6]];
    let s: &[i32] = &a[1][1..];
    s[0] * 10 + s[1]
}
