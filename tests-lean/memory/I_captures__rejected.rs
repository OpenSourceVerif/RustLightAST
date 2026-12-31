// A closure that uses a raw pointer has a reference to the pointer itself.
// expect: rejected E0506
pub fn case_raw_in_a_closure() -> i32 {
    let mut t = (1, 2); let p = &raw mut t;
    let c = || unsafe { (*p).0 += 1; (*p).1 };
    let r = c(); unsafe { (*p).1 = 7; } r * 100 + c() + t.0
}
