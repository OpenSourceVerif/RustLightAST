// 066. Pattern Matching / Pattern Kind / Array & Slice: [a, b, c], [first, .., last], [x, rest @ ..]

fn f(s: &[i32]) -> i32 {
    match s {
        [] => 0,
        [x] => *x,
        [first, .., last] => *first * 10 + *last,
    }
}

pub fn case_slices() -> i32 {
    f(&[]) + f(&[5]) * 100 + f(&[1, 2, 3])
}

pub fn case_rest() -> usize {
    let a = [1, 2, 3];
    let [_, rest @ ..] = &a;
    rest.len()
}
