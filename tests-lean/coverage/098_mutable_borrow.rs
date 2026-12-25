// 098. Borrowing & Lifetime / Borrow Rule / Mutable Borrow: let r = &mut x; *r += 1; (one writer, no reader)

pub fn case_write() -> i32 {
    let mut x = 5;
    {
        let r = &mut x;
        *r += 1;
        *r *= 2;
    }
    x
}

pub fn case_two_fields() -> i32 {
    let mut t = (1, 2);
    let a = &mut t.0;
    let b = &mut t.1;
    *a += 5;
    *b += *a;
    t.0 * 10 + t.1
}
