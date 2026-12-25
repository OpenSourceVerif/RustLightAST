// 087. Ownership & Drop / Move / Use After Move: rejected: let b = a; a.len(); (E0382)
// expect: rejected E0382

pub fn case_in_loop() -> i32 {
    let a = Box::new(3);
    let mut i = 0;
    while i < 2 {
        let _b = a;
        i += 1;
    }
    i
}
