// B. panics of indices and ranges

fn get(s: &[i32], i: usize) -> i32 {
    s[i]
}

fn part(s: &[i32], lo: usize, hi: usize) -> usize {
    let t: &[i32] = &s[lo..hi];
    t.len()
}

fn tail(s: &[i32], lo: usize) -> usize {
    let t: &[i32] = &s[lo..];
    t.len()
}

// The element is in the array, but not in the slice.
pub fn case_index() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    get(&a[1..3], 2)
}

pub fn case_range_end() -> usize {
    let a: [i32; 4] = [1, 2, 3, 4];
    part(&a, 1, 5)
}

pub fn case_range_start() -> usize {
    let a: [i32; 4] = [1, 2, 3, 4];
    tail(&a, 5)
}

pub fn case_range_order() -> usize {
    let a: [i32; 4] = [1, 2, 3, 4];
    part(&a, 3, 2)
}

pub fn case_range_of_a_part() -> usize {
    let a: [i32; 4] = [1, 2, 3, 4];
    part(&a[2..], 1, 3)
}
