// B. patterns of slices

fn number(s: &[i32]) -> i32 {
    match s {
        [] => 0,
        [x] => *x,
        [x, y] => *x * 10 + *y,
        [x, .., y] => *x * 100 + *y,
    }
}

fn sum(s: &[i32]) -> i32 {
    match s {
        [] => 0,
        [x, rest @ ..] => *x + sum(rest),
    }
}

fn swap_ends(s: &mut [i32]) {
    match s {
        [x, .., y] => {
            let t: i32 = *x;
            *x = *y;
            *y = t;
        }
        _ => {}
    }
}

pub fn case_by_length() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    number(&a[..0]) + number(&a[..1]) + number(&a[..2]) + number(&a)
}

pub fn case_first_and_rest() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    sum(&a)
}

pub fn case_write_both_ends() -> i32 {
    let mut a: [i32; 3] = [1, 2, 3];
    swap_ends(&mut a);
    a[0] * 100 + a[1] * 10 + a[2]
}
