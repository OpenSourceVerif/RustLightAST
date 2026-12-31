// L. Sorting, searching and comparing slices and vectors
use std::panic::{AssertUnwindSafe, catch_unwind};

pub fn case_sort() -> (i32, i32, i32) {
    let mut v = vec![3, 1, 2];
    v.sort();
    let mut a = [4, 9, 8, 7];
    a[1..].sort_unstable();
    (v[0] * 100 + v[1] * 10 + v[2], a[0] * 10 + a[1], a[2] * 10 + a[3])
}

// Elements that are equal keep their order.
pub fn case_by_key() -> i32 {
    let mut a = [(3, 1), (1, 2), (3, 3), (1, 4)];
    a.sort_by_key(|x| x.0);
    a.iter().fold(0, |n, x| n * 10 + x.1)
}

pub fn case_boxes() -> i32 {
    let mut v = vec![Box::new(1), Box::new(3), Box::new(2)];
    v.sort_by(|a, b| b.cmp(a));
    *v[0] * 100 + *v[1] * 10 + *v[2]
}

// More than 20 elements are sorted with a copy of a part of them.
pub fn case_many() -> (bool, u64) {
    let mut v: Vec<(u32, Box<u32>)> = Vec::new();
    let mut x = 7u32;
    for i in 0..70 {
        x = x.wrapping_mul(1103515245).wrapping_add(12345) >> 3;
        v.push((x % 6, Box::new(i)));
    }
    v.sort_by_key(|p| p.0);
    let mut hash = 0u64;
    for p in &v {
        hash = hash.wrapping_mul(31).wrapping_add((p.0 * 100 + *p.1) as u64);
    }
    (v.is_sorted(), hash)
}

// After a panic every element is there once.
pub fn case_panic() -> (bool, i32, i32) {
    let mut v = vec![Box::new(3), Box::new(1), Box::new(2), Box::new(0)];
    let mut calls = 0;
    let result = catch_unwind(AssertUnwindSafe(|| {
        v.sort_by(|a, b| {
            calls += 1;
            if calls == 5 {
                panic!("a comparison")
            }
            a.cmp(b)
        })
    }));
    (result.is_err(), *v[0] * 1000 + *v[1] * 100 + *v[2] * 10 + *v[3], calls)
}

pub fn case_panic_in_a_merge() -> (bool, i32) {
    let mut v: Vec<Box<i32>> = (0..60).map(|i| Box::new((i * 37) % 60)).collect();
    let result = catch_unwind(AssertUnwindSafe(|| {
        v.sort_by(|a, b| {
            if **a == 59 && **b == 58 {
                panic!("a comparison")
            }
            a.cmp(b)
        })
    }));
    (result.is_err(), v.iter().map(|x| **x).sum())
}

pub fn case_dedup() -> (usize, i32, usize, i32) {
    let mut v = vec![Box::new(1), Box::new(1), Box::new(2), Box::new(1)];
    v.dedup();
    let mut w = vec![10, 11, 20, 21, 12];
    w.dedup_by_key(|x| *x / 10);
    (v.len(), *v[1], w.len(), w[1])
}

pub fn case_contains() -> (bool, bool, bool) {
    let v = vec![String::from("a"), String::from("b")];
    (v.contains(&String::from("b")), [1, 2].contains(&3), ["a"].contains(&"a"))
}

pub fn case_start_and_end() -> (bool, bool, bool, bool) {
    let v = vec![1, 2, 3];
    (v.starts_with(&[1, 2]), v.ends_with(&v[1..]), v.starts_with(&[]), [1].starts_with(&[1, 2]))
}

// Of several elements that are equal, it is the same as in Rust.
pub fn case_binary_search() -> (usize, usize, usize, usize) {
    let v = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55];
    let pairs = [(0, 1), (1, 2), (2, 5)];
    (
        v.binary_search(&1).unwrap(),
        v.binary_search(&4).unwrap_err(),
        pairs.binary_search_by_key(&5, |x| x.1).unwrap(),
        pairs.binary_search_by(|x| x.0.cmp(&3)).unwrap_err(),
    )
}
