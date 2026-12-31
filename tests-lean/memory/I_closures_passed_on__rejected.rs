// The borrows of a closure last while it is used, and to its end if its drop uses them.
fn give<F>(f: F) -> F { f }
struct Noted<'a>(&'a mut u64);
impl Drop for Noted<'_> { fn drop(&mut self) { *self.0 += 10; } }

// expect: rejected E0503
pub fn case_dropped_at_the_end() -> u64 {
    let mut x: u64 = 1;
    let n = Noted(&mut x);
    let g = give(move || *n.0 + 1);
    let y = g();
    x += y;
    x
}

// expect: rejected E0503
pub fn case_used_later() -> u64 {
    let mut x: u64 = 1;
    let mut g = give(|| { x += 1; 3u64 });
    x += 1;
    g()
}

// expect: rejected E0499
pub fn case_in_an_option() -> u64 {
    let mut x: u64 = 1;
    let mut g = Some(|| { x += 1; 3u64 });
    let r = &mut x;
    *r += g.as_mut().unwrap()();
    *r
}

// expect: rejected E0382
pub fn case_moved_twice() -> u64 {
    let mut x: u64 = 1;
    let g = give(|| { x += 1; x });
    let h = g;
    let mut k = g;
    k() + { let mut h = h; h() }
}

// expect: rejected E0506
pub fn case_raw_pointer_captured() -> u64 {
    let mut a = 5u64;
    let mut p: *mut u64 = &mut a;
    let g = || p as usize;
    p = std::ptr::null_mut();
    g() as u64 + p.is_null() as u64
}
