// 101. Borrowing & Lifetime / Borrow Rule / Reborrow: &mut *r, &*r, passing r to fn f(x: &mut i32)
// expect: rejected E0503

pub fn case_both_used() -> i32 {
    let mut x = 1;
    let r = &mut x;
    let s = &mut *r;
    *r += 1;
    *s += 1;
    x
}
