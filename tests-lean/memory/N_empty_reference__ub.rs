// A reference without bytes from the number of a storage.
// expect: ub alias
pub fn case_start() -> u8 {
    let mut x: u8 = 1;
    let p: *mut u8 = &raw mut x;
    let n: usize = p as usize;
    unsafe {
        let r: &[u8; 0] = &*(n as *const [u8; 0]);
        let q: *const u8 = &raw const *r as *const u8;
        *p = 2;
        *q
    }
}
