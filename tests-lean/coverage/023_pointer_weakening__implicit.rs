// 023. Types / Conversion / Pointer Weakening: &mut T → &T
// part: implicit

fn read(r: &i32) -> i32 {
    *r
}

pub fn case_argument() -> i32 {
    let mut x = 4;
    let r = &mut x;
    *r += 1;
    read(r)
}

pub fn case_let() -> i32 {
    let mut x = 4;
    let r = &mut x;
    let s: &i32 = r;
    *s
}
