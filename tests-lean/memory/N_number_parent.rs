// What a reference was made from is not decided when it is made from a number, but by every use of it.
// expect: u32 3
pub fn case_outside() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    let n: usize = p as usize;
    unsafe {
        let q: *mut [u32; 2] = &raw mut *(&mut *(p as *mut [u32; 2]));
        let _m: usize = q as usize;
        *p = 3;
        let r: &u32 = &*((n + 4) as *const u32);
        *(&raw const *r).wrapping_sub(1)
    }
}

// expect: u32 3
pub fn case_raw() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    let n: usize = p as usize;
    unsafe {
        let q: *mut [u32; 2] = &raw mut *(&mut *(p as *mut [u32; 2]));
        let _m: usize = q as usize;
        *p = 3;
        *((n + 4) as *const u32).wrapping_sub(1)
    }
}

// expect: u32 5
pub fn case_mutable() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    let n: usize = p as usize;
    unsafe {
        let q: *mut [u32; 2] = &raw mut *(&mut *(p as *mut [u32; 2]));
        let _m: usize = q as usize;
        *p = 3;
        let r: &mut u32 = &mut *((n + 4) as *mut u32);
        *(&raw mut *r).wrapping_sub(1) = 5;
    }
    x[0]
}
