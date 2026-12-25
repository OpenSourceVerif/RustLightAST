// 101. Borrowing & Lifetime / Borrow Rule / Reborrow: &mut *r, &*r, passing r to fn f(x: &mut i32)

fn add(r: &mut i32) {
    *r += 1;
}

pub fn case_explicit() -> i32 {
    let mut x = 1;
    let r = &mut x;
    {
        let s = &mut *r;
        *s += 5;
    }
    *r += 1;
    let t = &*r;
    *t
}

pub fn case_implicit() -> i32 {
    let mut x = 1;
    let r = &mut x;
    add(r);
    add(r);
    *r
}
