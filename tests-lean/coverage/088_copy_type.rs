// 088. Ownership & Drop / Copy & Clone / Copy Type: scalars, &T, #[derive(Clone, Copy)] struct P(i32);

#[derive(Clone, Copy)]
struct P(i32);

#[derive(Clone, Copy)]
enum E {
    A(P),
    B,
}

pub fn case_struct() -> i32 {
    let p = P(1);
    let mut q = p;
    q.0 = 5;
    p.0 * 10 + q.0
}

pub fn case_enum() -> i32 {
    let e = E::A(P(4));
    let f = e;
    let a = match e {
        E::A(p) => p.0,
        E::B => 0,
    };
    a + match f {
        E::A(p) => p.0,
        E::B => 0,
    }
}

pub fn case_reference() -> i32 {
    let x = 3;
    let r = &x;
    let s = r;
    *r + *s
}
