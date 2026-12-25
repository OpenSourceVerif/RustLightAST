// L. a pattern asks for a value only where it reads or takes one

struct P {
    x: i32,
    b: Box<i32>,
}

fn unset() -> bool {
    false
}

pub fn case_other_field() -> i32 {
    let p = P { x: 1, b: Box::new(2) };
    let P { b, .. } = p;
    let P { x, .. } = p;
    *b + x
}

pub fn case_other_part_of_tuple() -> i32 {
    let t = (Box::new(1), Box::new(2));
    let (_, second) = t;
    match t {
        (first, _) => *first * 10 + *second,
    }
}

pub fn case_other_elements() -> i32 {
    let a = [Box::new(1), Box::new(2), Box::new(3)];
    let [_, rest @ ..] = a;
    let [first, _, _] = a;
    *first * 100 + *rest[0] * 10 + *rest[1]
}

pub fn case_struct_without_value() -> i32 {
    let p = P { x: 1, b: Box::new(2) };
    let q = p;
    let P { .. } = p;
    let _ = p.b;
    match p {
        P { .. } => q.x + *q.b,
    }
}

pub fn case_array_without_value() -> i32 {
    let a = [Box::new(1), Box::new(2)];
    let b = a;
    let [_, _] = a;
    let [..] = a;
    *b[0]
}

pub fn case_never_set() -> i32 {
    let t: (i32, (i32, i32));
    let (_, (_, _)) = t;
    if unset() {
        t = (1, (2, 3));
        return t.0;
    }
    7
}

pub fn case_option_beside() -> i32 {
    let t = (Some(5), Box::new(2));
    let (_, b) = t;
    if let (Some(x), _) = t { x + *b } else { 0 }
}

pub fn case_closure_reads_field() -> i32 {
    let p = P { x: 1, b: Box::new(2) };
    let f = || {
        let P { x, .. } = p;
        x
    };
    f() + f() + *p.b
}

fn longer<'a, 'b>(p: *const &'a i32) -> *const &'b i32 {
    p as *const &'b i32
}

pub fn case_pointer_cast() -> i32 {
    let x = 4;
    let r = &x;
    let p = longer(&r);
    unsafe { **p }
}
