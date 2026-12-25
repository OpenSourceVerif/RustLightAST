// 007. Types / Compound / Tuple: (i32, bool), (1, true), t.0

fn swap(t: (i32, bool)) -> (bool, i32) {
    (t.1, t.0)
}

pub fn case_fields() -> i32 {
    let mut t = (1, true);
    t.0 += 4;
    let u = swap(t);
    if u.0 { u.1 } else { 0 }
}

pub fn case_nested() -> u8 {
    let t = ((1u8, 2u8), 3u8);
    t.0.1 * 10 + t.1
}

pub fn case_one() -> u8 {
    let t = (7u8,);
    t.0
}
