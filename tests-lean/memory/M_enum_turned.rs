// Another variant after a write of bytes: for each byte the same is allowed as before.
pub enum E { A(u64, u64), B(i32) }

// expect: u8 4
pub fn case_false_alias() -> u8 {
    let mut x: E = E::B(1);
    let p: *mut E = &raw mut x;
    unsafe {
        let r: &mut E = &mut *p;
        let q: *mut u8 = &raw mut *r as *mut u8;
        *(p as *mut u64) = 0;
        *q.add(9) = 4;
        *q.add(9)
    }
}
