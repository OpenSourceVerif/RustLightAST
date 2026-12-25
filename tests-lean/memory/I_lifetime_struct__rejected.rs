// I. conflicts through references in structs

struct Holder<'a> {
    r: &'a i32,
}

struct Writer<'a> {
    r: &'a mut i32,
}

fn hold<'a>(r: &'a i32) -> Holder<'a> {
    Holder { r: r }
}

// expect: rejected E0597
pub fn case_value_gone() -> i32 {
    let y: i32 = 1;
    let mut h: Holder = Holder { r: &y };
    let a: i32 = *h.r;
    {
        let x: i32 = 5;
        h = Holder { r: &x };
    }
    a + *h.r
}

// expect: rejected E0506
pub fn case_write_while_held() -> i32 {
    let mut x: i32 = 5;
    let h: Holder = hold(&x);
    x = 6;
    *h.r
}

// expect: rejected E0499
pub fn case_two_writers() -> i32 {
    let mut x: i32 = 5;
    let v: Writer = Writer { r: &mut x };
    let w: Writer = Writer { r: &mut x };
    *v.r = 1;
    *w.r = 2;
    x
}

// To give the field another reference does not end the borrow of x, unlike to
// give the whole struct another value.
// expect: rejected E0506
pub fn case_other_reference_in_the_field() -> i32 {
    let mut x: i32 = 5;
    let y: i32 = 6;
    let mut h: Holder = Holder { r: &x };
    let a: i32 = *h.r;
    h.r = &y;
    x = 7;
    a + *h.r
}
