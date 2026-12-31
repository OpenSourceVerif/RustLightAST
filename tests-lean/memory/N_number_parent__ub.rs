// Only one pointer was exposed, and it does not allow the access.
// expect: ub alias
pub fn case_only_one() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe {
        let q: *mut [u32; 2] = &raw mut *(&mut *(p as *mut [u32; 2]));
        let n: usize = q as usize;
        *p = 3;
        let r: &u32 = &*((n + 4) as *const u32);
        *(&raw const *r).wrapping_sub(1)
    }
}
