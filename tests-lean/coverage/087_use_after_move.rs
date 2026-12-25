// 087. Ownership & Drop / Move / Use After Move: rejected: let b = a; a.len(); (E0382)

pub fn case_only_one_branch() -> i32 {
    let a = Box::new(3);
    let c = false;
    if c {
        let _b = a;
        0
    } else {
        *a
    }
}
