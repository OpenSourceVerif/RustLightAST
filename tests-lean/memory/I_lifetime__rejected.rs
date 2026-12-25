// I. bodies that do not keep what the signature says

struct Holder<'a> {
    r: &'a i32,
}

fn second<'a, 'b>(a: &'a i32, b: &'b i32) -> &'a i32 {
    if *a > 0 { a } else { b }
}

// expect: rejected lifetime
pub fn case_other_lifetime() -> i32 {
    *second(&1, &2)
}

fn forever<'a>(r: &'a i32) -> &'static i32 {
    r
}

// expect: rejected lifetime
pub fn case_static() -> i32 {
    *forever(&1)
}

fn put<'a, 'b>(h: &mut Holder<'a>, r: &'b i32) {
    h.r = r;
}

// expect: rejected lifetime
pub fn case_into_a_field() -> i32 {
    let mut h: Holder = Holder { r: &1 };
    put(&mut h, &2);
    *h.r
}

fn larger<'a>(a: &'a i32, b: &i32) -> &'a i32 {
    if *a > *b { a } else { b }
}

// expect: rejected E0621
pub fn case_parameter_without_a_name() -> i32 {
    *larger(&1, &2)
}

fn keep(r: &'static i32) -> i32 {
    *r
}

fn escape(r: &i32) -> i32 {
    keep(r)
}

// expect: rejected E0521
pub fn case_parameter_as_static() -> i32 {
    escape(&1)
}
