// 087. Ownership & Drop / Move / Use After Move: rejected: let b = a; a.len(); (E0382)
// expect: rejected E0382

pub fn case_read() -> i32 {
    let a = Box::new(3);
    let b = a;
    *a + *b
}
