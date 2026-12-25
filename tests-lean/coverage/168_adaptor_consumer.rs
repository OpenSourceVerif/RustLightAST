// 168. Standard Library / Iterator / Adaptor & Consumer: v.iter().map(|x| x * 2).filter(|x| *x > 1).collect::<Vec<_>>(), .sum()

pub fn case_collect() -> i32 {
    let v = vec![0, 1, 2];
    let w = v
        .iter()
        .map(|x| x * 2)
        .filter(|x| *x > 1)
        .collect::<Vec<_>>();
    w[0] * 10 + w[1]
}

pub fn case_sum() -> i32 {
    (1..=4).zip(2..).map(|(a, b)| a * b).sum()
}

pub fn case_fold() -> i32 {
    [1, 2, 3]
        .iter()
        .rev()
        .enumerate()
        .fold(0, |s, (i, x)| s * 10 + i as i32 * *x)
}
