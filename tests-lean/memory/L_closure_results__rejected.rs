// L. A closure that is given to a generic function returns what it got or captured

fn apply<A, B, F: Fn(A) -> B>(a: A, f: F) -> B {
    f(a)
}

fn apply_where<'a, B, F>(a: &'a i32, f: F) -> B
where
    F: FnOnce(&'a i32) -> B,
{
    f(a)
}

fn same<'a, F: Fn(&i32) -> &i32>(a: &'a i32, f: F) -> &'a i32 {
    f(a)
}

fn id(x: &i32) -> &i32 {
    x
}

// expect: rejected E0502
pub fn case_argument() -> i32 {
    let mut v = vec![1, 2];
    let r = apply(&v[1], |x| x);
    v.push(3);
    *r
}

// expect: rejected E0502
pub fn case_argument_in_an_option() -> i32 {
    let mut v = vec![1, 2];
    let r = apply_where(&v[1], |x| Some(x));
    v.push(3);
    *r.unwrap()
}

// expect: rejected E0502
pub fn case_captured() -> i32 {
    let mut v = vec![1, 2];
    let r = apply(1, |i: usize| &v[i]);
    v.push(3);
    *r
}

// expect: rejected E0502
pub fn case_for_every_lifetime() -> i32 {
    let mut v = vec![1, 2];
    let r = same(&v[1], |x| x);
    v.push(3);
    *r
}

// expect: rejected E0502
pub fn case_function() -> i32 {
    let mut v = vec![1, 2];
    let r = apply(&v[1], id);
    v.push(3);
    *r
}

// expect: rejected E0502
pub fn case_reference_to_a_function() -> i32 {
    let mut v = vec![1, 2];
    let r = apply(&v[1], &id);
    v.push(3);
    *r
}

// expect: rejected E0502
pub fn case_option_map() -> i32 {
    let mut v = vec![1, 2];
    let r = v.first().map(|x| x);
    v.push(3);
    *r.unwrap()
}

// expect: rejected E0597
pub fn case_ended() -> i32 {
    let r;
    {
        let n = 1;
        r = apply(&n, |x| x);
    }
    *r
}
