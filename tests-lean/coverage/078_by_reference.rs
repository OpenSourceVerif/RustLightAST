// 078. Functions & Methods / Parameter & Return / By Reference: fn len(s: &str) -> usize, fn push(v: &mut Vec<i32>)

struct Counter {
    n: i32,
}

fn read(c: &Counter) -> i32 {
    c.n
}

fn add(c: &mut Counter, k: i32) {
    c.n += k;
}

pub fn case_references() -> i32 {
    let mut c = Counter { n: 1 };
    add(&mut c, 5);
    add(&mut c, 6);
    read(&c)
}
