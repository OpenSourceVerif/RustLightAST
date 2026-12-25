// 092. Ownership & Drop / Drop / Drop on Reassignment: s = String::from("new"); (the old value is dropped first)

pub fn case_box() -> i32 {
    let mut b = Box::new(1);
    let mut i = 0;
    while i < 3 {
        b = Box::new(*b * 2);
        i += 1;
    }
    *b
}
