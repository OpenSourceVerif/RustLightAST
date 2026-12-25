// K. types that are only known later, and jumps

use std::mem::MaybeUninit;

pub fn case_later() -> usize {
    let mut v = Vec::new();
    let x;
    let mut o = None;
    let n = 200;
    v.push(n);
    x = v[0];
    if o.is_none() {
        o = Some(x);
    }
    let y: u8 = o.unwrap();
    y as usize + v.len()
}

pub fn case_from_the_result() -> i32 {
    fn id<T>(x: T) -> T {
        x
    }
    fn zero<T: Default>() -> T {
        T::default()
    }
    let a: i64 = id(1 << 40);
    let b: (u8, bool) = (zero(), zero());
    let c: Option<i32> = zero();
    if a > 1 && b.0 == 0 && !b.1 && c.is_none() { id::<i32>(3) } else { zero() }
}

pub fn case_holes() -> i32 {
    let v: Vec<_> = vec![1, 2];
    let r: Result<_, i32> = Ok(v[1]);
    let p: *const _ = &v[0];
    let u: MaybeUninit<_> = MaybeUninit::new(5);
    unsafe { r.unwrap() * 100 + *p * 10 + u.assume_init() }
}

pub fn case_closures() -> i32 {
    let add = |a, b| a + b;
    let apply = |f: &dyn Fn(i32) -> i32, x| f(x);
    let v = Some(3).map(|x| x * 2).unwrap_or(0);
    let w = Some(3).and_then(|x| if x > 5 { Some(x) } else { None }).unwrap_or_else(|| 9);
    add(1, 2) * 1000 + apply(&|y| y + v, 4) * 10 + w
}

pub fn case_loop_values() -> i32 {
    let mut i = 0;
    let a = loop {
        i += 1;
        if i == 3 {
            continue;
        }
        if i > 5 {
            break i * 2;
        }
    };
    let b = 'outer: loop {
        loop {
            i += 1;
            if i % 7 == 0 {
                break 'outer i;
            }
        }
    };
    let c = 'block: {
        if b > 100 {
            break 'block 1;
        }
        2
    };
    a * 100 + b * 10 + c
}

pub fn case_jumps_in_arms() -> i32 {
    let mut n = 0;
    'rows: for i in 0..5 {
        for j in 0..=i {
            let k = match (i, j) {
                (1, _) => continue 'rows,
                (4, _) => break 'rows,
                (_, 1) => continue,
                (a, b) => a * 10 + b,
            };
            n += k;
        }
    }
    n
}

fn first_even(v: &[i32]) -> Option<usize> {
    let mut i = 0;
    while let Some(x) = v.get(i) {
        if *x % 2 == 0 {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub fn case_while_let() -> usize {
    let mut v = vec![1, 3, 4, 5];
    let Some(n) = first_even(&v) else { panic!("no even number") };
    let mut m = 0;
    while let Some(x) = v.pop() {
        m = m * 10 + x;
    }
    n * 10000 + m as usize
}

fn head(v: &[i32]) -> i32 {
    match v {
        [] => 0,
        [x] => *x,
        [first, .., last] => first * 10 + last,
    }
}

pub fn case_slice_patterns() -> i32 {
    let a = [1, 2, 3, 4];
    let [x, rest @ ..] = &a;
    let [.., y, _] = a;
    let &[p, q] = &[8, 9];
    let mut b = [1, 2, 3];
    if let [f, _, l] = &mut b {
        *f += 4;
        *l += *f;
    }
    let long = head(&a) * 100 + head(&a[..1]) * 10 + head(&[]);
    long * 1000 + (x + rest.len() as i32 + y + p + q) * 10 + b[2]
}

pub fn case_ranges() -> i32 {
    let mut a = [0, 1, 2, 3, 4, 5];
    let n = a.len();
    let s = &mut a[2..n - 1];
    s[0] = 7;
    let t: &[i32] = &s[1..=2];
    let k = t.len() as i32;
    let w = &a[..];
    k * 1000 + w[1..][1] * 100 + a[..2].len() as i32
}

pub fn case_casts() -> i32 {
    let e = Kind::C;
    let x = -1i8;
    let p = &x as *const i8;
    let same = p == &x as *const _;
    let null = std::ptr::null::<i8>() as usize as i32;
    (x as u8 as i32) * 10 + e as i32 + same as i32 + null
}

#[allow(dead_code)]
#[derive(Clone, Copy)]
#[repr(u8)]
enum Kind {
    A,
    B,
    C,
}
