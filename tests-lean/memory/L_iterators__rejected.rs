// L. The methods of iterators: types that do not fit

struct Up(u32);

impl Iterator for Up {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        self.0 += 1;
        Some(self.0)
    }
}

trait Count {
    fn count(self) -> usize;
}

impl Count for Up {
    fn count(self) -> usize {
        1
    }
}

// expect: rejected E0283
pub fn case_sum_of_unknown_type() -> i32 {
    let a = [1, 2];
    let _s = a.iter().sum();
    1
}

// expect: rejected E0277
pub fn case_sum_of_other_type() -> i32 {
    [1u8, 2].iter().sum()
}

// expect: rejected E0277
pub fn case_sum_of_no_number() -> bool {
    [1u8, 2].iter().sum()
}

// expect: rejected E0277
pub fn case_sum_of_parameter() -> i32 {
    fn sum<T: Copy>(s: &[T]) -> T {
        s.iter().copied().sum()
    }
    sum(&[1, 2])
}

// expect: rejected E0283
pub fn case_collect_unknown() -> i32 {
    let _v = [1, 2].iter().collect();
    1
}

// expect: rejected E0277
pub fn case_collect_other_items() -> usize {
    let v: Vec<i32> = [1, 2].iter().collect();
    v.len()
}

// expect: rejected E0277
pub fn case_collect_number() -> u32 {
    [1, 2].iter().collect()
}

// expect: rejected E0277
pub fn case_rev_without_end() -> u32 {
    let _r = Up(1).rev();
    1
}

// expect: rejected E0277
pub fn case_copied() -> usize {
    let v = vec![vec![1]];
    let _c = v.iter().copied();
    1
}

// expect: rejected E0034
pub fn case_two_methods() -> usize {
    Up(1).count()
}

// expect: rejected E0308
pub fn case_fold() -> i32 {
    [1, 2].iter().fold(0, |_, _| true)
}

// expect: rejected E0308
pub fn case_ends_of_two_types() -> u8 {
    let r = 1u8..2u16;
    r.start
}

// expect: rejected E0277
pub fn case_range_of_pointers() -> usize {
    let a = [1, 2];
    let mut n = 0;
    for _ in a.as_ptr_range() {
        n += 1;
    }
    n
}

// expect: rejected E0599
pub fn case_next_of_pointers() -> bool {
    let a = [1, 2];
    a.as_ptr_range().next().is_some()
}
