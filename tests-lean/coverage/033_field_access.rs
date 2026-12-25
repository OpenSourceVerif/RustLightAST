// 033. Expressions & Operations / Place / Field Access: p.x, t.0, p.inner.y

struct Inner {
    y: i32,
}

struct Outer {
    inner: Inner,
    t: (i32, i32),
}

pub fn case_nested() -> i32 {
    let mut p = Outer {
        inner: Inner { y: 3 },
        t: (4, 5),
    };
    p.inner.y += 1;
    p.inner.y * 10 + p.t.1
}

pub fn case_through_reference() -> i32 {
    let p = Outer {
        inner: Inner { y: 3 },
        t: (4, 5),
    };
    let r = &p;
    r.inner.y + r.t.0
}

pub fn case_through_box() -> i32 {
    let p = Box::new(Outer {
        inner: Inner { y: 3 },
        t: (4, 5),
    });
    p.inner.y
}
