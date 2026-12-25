// 015. Types / Reference & Pointer / Mutable Reference: &mut T, &mut x

fn bump(r: &mut i32) {
    *r += 1;
}

pub fn case_write() -> i32 {
    let mut x = 4;
    let r = &mut x;
    *r = 7;
    bump(r);
    bump(&mut x);
    x
}

pub fn case_to_field() -> i32 {
    let mut t = (1, 2);
    bump(&mut t.1);
    t.0 * 10 + t.1
}
