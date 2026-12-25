// 023. Types / Conversion / Pointer Weakening: &mut T → &T

fn read(r: &i32) -> i32 {
    *r
}

pub fn case_reborrow() -> i32 {
    let mut x = 4;
    let r = &mut x;
    *r += 1;
    read(&*r)
}
