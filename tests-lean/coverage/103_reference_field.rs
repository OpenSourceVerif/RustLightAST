// 103. Borrowing & Lifetime / Reference in Data / Reference Field: struct View<'a> { s: &'a str }

struct View<'a> {
    n: &'a i32,
    m: &'a mut i32,
}

pub fn case_fields() -> i32 {
    let x = 3;
    let mut y = 4;
    {
        let v = View { n: &x, m: &mut y };
        *v.m += *v.n;
    }
    y
}
