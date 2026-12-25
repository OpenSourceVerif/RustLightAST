// K. what the compiler converts without a word

use std::rc::Rc;

fn add(r: &mut i32, n: i32) {
    *r += n;
}

fn get(r: &i32) -> i32 {
    *r
}

pub fn case_reborrow_in_calls() -> i32 {
    let mut x: i32 = 1;
    let r = &mut x;
    add(r, 2);
    add(r, 3);
    *r += 1;
    get(r)
}

pub fn case_reborrow_by_type() -> i32 {
    let mut x = 1;
    let r = &mut x;
    {
        let s: &mut i32 = r;
        *s = 5;
    }
    {
        let t: &mut _ = r;
        *t += 1;
    }
    *r
}

struct Pair<'a> {
    a: &'a mut i32,
    b: &'a i32,
}

pub fn case_reborrow_in_fields() -> i32 {
    let mut x = 1;
    let mut y = 2;
    let r = &mut x;
    let q = &mut y;
    {
        let p = Pair { a: r, b: q };
        *p.a += *p.b;
    }
    *r += 10;
    *q += 1;
    *r * 100 + *q
}

pub fn case_reborrow_of_a_field() -> i32 {
    let mut x = 1;
    let y = 2;
    let mut p = Pair { a: &mut x, b: &y };
    add(p.a, 4);
    add(p.a, *p.b);
    let s = &mut p;
    add(s.a, 1);
    *p.a
}

fn both<'a>(first: bool, a: &'a mut i32, b: &'a mut i32) -> &'a mut i32 {
    if first { a } else { b }
}

fn pick<'a>(n: i32, a: &'a mut i32, b: &'a mut i32) -> &'a mut i32 {
    match n {
        0 => a,
        1 => b,
        _ => return a,
    }
}

pub fn case_branches() -> i32 {
    let mut x = 1;
    let mut y = 2;
    *both(true, &mut x, &mut y) += 10;
    *both(false, &mut x, &mut y) += 20;
    *pick(1, &mut x, &mut y) += 100;
    *pick(5, &mut x, &mut y) += 200;
    x * 1000 + y
}

fn second<T>(_a: T, b: T) -> T {
    b
}

pub fn case_generic() -> i32 {
    let mut x = 1;
    let mut y = 2;
    let r = &mut y;
    *second(&mut x, r) += 5;
    *r += 1;
    y
}

pub fn case_dereferences() -> i32 {
    let b: Box<Box<i32>> = Box::new(Box::new(7));
    let r: Rc<Box<i32>> = Rc::new(Box::new(5));
    let x = 3;
    let s: &&&i32 = &&&x;
    let t: &i32 = &b;
    get(&b) * 1000 + get(&r) * 100 + get(s) * 10 + *t
}

pub fn case_mutable_through_boxes() -> i32 {
    let mut b: Box<Box<i32>> = Box::new(Box::new(7));
    add(&mut b, 1);
    let r = &mut b;
    add(r, 2);
    let s: &i32 = r;
    *s
}

fn sum(s: &[i32]) -> i32 {
    let mut n = 0;
    for i in 0..s.len() {
        n += s[i];
    }
    n
}

fn fill(s: &mut [i32], n: i32) {
    let mut i = 0;
    while i < s.len() {
        s[i] = n;
        i += 1;
    }
}

pub fn case_slices() -> i32 {
    let mut a = [1, 2, 3];
    let v = vec![4, 5];
    let b = Box::new(vec![6]);
    let r = &mut a;
    fill(r, 9);
    r[0] = 1;
    sum(&a) * 100 + sum(&v) * 10 + sum(&b)
}

pub fn case_slices_of_two_lengths() -> i32 {
    let mut n = 0;
    let parts: [&[i32]; 3] = [&[1, 2], &[3], &[]];
    for i in 0..3 {
        n = n * 10 + sum(parts[i]);
    }
    let s: &[i32] = if n > 0 { &[1, 2, 3] } else { &[4] };
    n * 10 + sum(s)
}

pub fn case_raw_pointers() -> i32 {
    let mut x = 5;
    let p: *mut i32 = &mut x;
    let q: *const i32 = p;
    let r = &mut x as *mut i32 as *const i32;
    unsafe { if p == r as *mut i32 && q == r && r == p { *q } else { 0 } }
}

pub fn case_array_pointers() -> i32 {
    let mut a = [1, 2, 3];
    let p = &mut a as *mut i32;
    unsafe { *p.add(1) = 7 };
    let q = &raw mut a as *mut i32;
    unsafe { *q.add(2) = 8 };
    let s: *const [i32] = &a;
    unsafe {
        (&*s).len() as i32 * 100 + a[1] * 10 + a[2]
    }
}

pub fn case_shared_from_a_block() -> i32 {
    let mut x = 5;
    let r = &mut x;
    let s: &i32 = { r };
    *s
}

fn ends(n: i32) -> i32 {
    let x: i32 = if n > 3 { return 1 } else { n };
    let y: i32 = match x {
        0 => panic!("zero"),
        1 => return 7,
        k => k,
    };
    y * 2
}

pub fn case_never() -> i32 {
    ends(9) * 100 + ends(1) * 10 + ends(2)
}

pub fn case_comparison_of_references() -> bool {
    let a = 5;
    let b = 5;
    let r = &a;
    let s = &b;
    r == s && &r == &s && *r == b && !(r != s) && Box::new(1) < Box::new(2)
}

pub fn case_operators_on_references() -> i32 {
    let a = 5;
    let r = &a;
    r + 1 + r * r + 2 * r
}
