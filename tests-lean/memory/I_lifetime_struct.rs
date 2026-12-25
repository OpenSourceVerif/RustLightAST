// I. references in structs, and lifetimes that outlive others

struct Holder<'a> {
    r: &'a i32,
}

struct Writer<'a> {
    r: &'a mut i32,
    n: i32,
}

struct Two<'a, 'b> {
    a: &'a i32,
    b: &'b i32,
}

fn hold<'a>(r: &'a i32) -> Holder<'a> {
    Holder { r: r }
}

fn write(w: &mut Writer) {
    *w.r += w.n;
    w.n += 1;
}

fn first<'a, 'b>(t: &Two<'a, 'b>) -> &'a i32 {
    t.a
}

fn longer<'a: 'b, 'b>(a: &'a i32, b: &'b i32) -> &'b i32 {
    if *a > *b { a } else { b }
}

pub fn case_mutable() -> i32 {
    let mut x: i32 = 5;
    let mut w: Writer = Writer { r: &mut x, n: 1 };
    write(&mut w);
    write(&mut w);
    x
}

pub fn case_assigned_again() -> i32 {
    let mut x: i32 = 5;
    let y: i32 = 6;
    let mut h: Holder = Holder { r: &x };
    let a: i32 = *h.r;
    h = hold(&y);
    x = 7;
    a * 100 + *h.r * 10 + x
}

// The result borrows from x, not from y or from the struct.
pub fn case_longer_than_the_struct() -> i32 {
    let x: i32 = 5;
    let mut r: &i32 = &x;
    let a: i32 = *r;
    {
        let y: i32 = 6;
        let t: Two = Two { a: &x, b: &y };
        r = first(&t);
        if *t.b == 0 {
            return 0;
        }
    }
    a * 10 + *r
}

pub fn case_bound() -> i32 {
    let x: i32 = 3;
    let y: i32 = 4;
    *longer(&x, &y)
}
