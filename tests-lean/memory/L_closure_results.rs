// L. A closure that is given to a generic function: what it returns

fn apply<A, B, F: Fn(A) -> B>(a: A, f: F) -> B {
    f(a)
}

fn choose<A, B, C, F>(a: A, b: B, f: F) -> C
where
    F: FnOnce(A, B) -> C,
{
    f(a, b)
}

fn same<'a, F: Fn(&i32) -> &i32>(a: &'a i32, f: F) -> &'a i32 {
    let n = 1;
    f(&n);
    f(a)
}

pub fn case_captured() -> i32 {
    let v = vec![1, 2];
    let r = apply(1, |i: usize| &v[i]);
    *r
}

pub fn case_nothing_of_the_argument() -> i32 {
    let mut v = vec![1, 2];
    let r = apply(&v, |_| &5);
    let n = apply(&v, |v| v.len());
    v.push(3);
    *r * 10 + n as i32
}

pub fn case_one_of_two() -> i32 {
    let v = vec![1, 2];
    let mut w = vec![4];
    let r = choose(&v[1], &w[0], |x, y| if *y > 1 { x } else { &9 });
    w.push(3);
    *r
}

pub fn case_for_every_lifetime() -> i32 {
    let mut v = vec![1, 2];
    let r = *same(&v[1], |x| x);
    v.push(r);
    v[2]
}

pub fn case_function() -> i32 {
    fn constant(_: &i32) -> &'static i32 {
        &4
    }
    let mut v = vec![1, 2];
    let r = apply(&v[1], constant);
    v.push(3);
    *r
}

pub fn case_option() -> i32 {
    let mut v = vec![1, 2];
    let n = v.first().map(|x| x).copied_or(7);
    v.push(n);
    v[2]
}

trait CopiedOr {
    fn copied_or(self, other: i32) -> i32;
}

impl CopiedOr for Option<&i32> {
    fn copied_or(self, other: i32) -> i32 {
        match self {
            Some(x) => *x,
            None => other,
        }
    }
}

struct Holder<F>(F);

fn hold<F: FnMut()>(f: F) -> Holder<F> {
    Holder(f)
}

pub fn case_unused_in_a_struct() -> i32 {
    let mut n = 1;
    let _held = hold(|| n += 1);
    n
}
