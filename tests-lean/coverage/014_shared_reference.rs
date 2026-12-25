// 014. Types / Reference & Pointer / Shared Reference: &T, &x

fn add(a: &i32, b: &i32) -> i32 {
    *a + *b
}

pub fn case_two_readers() -> i32 {
    let x = 4;
    let r = &x;
    let s = r;
    add(r, s) + x
}

pub fn case_reference_to_reference() -> i32 {
    let x = 6;
    let r = &x;
    let rr = &r;
    **rr
}

pub fn case_to_field() -> i32 {
    let t = (1, 2);
    let r = &t.1;
    *r
}
