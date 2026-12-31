// A pointer made from a number may use any of the exposed tags, not only the last one that can read.
pub fn case_write_after_a_shared_reference() -> i32 {
    let mut x: i32 = 1;
    let p: *mut i32 = &raw mut x;
    unsafe {
        let n: usize = p as usize;
        let r: &i32 = &*p;
        let k: usize = r as *const i32 as usize;
        *(n as *mut i32) = 5 + (k - n) as i32;
    }
    x
}

fn both(r: &mut u32, p: *mut u32) -> usize {
    unsafe {
        let n: usize = p as usize;
        let k: usize = &raw mut *r as usize;
        let _old: u32 = *p;
        *((k - 4) as *mut u32) = 5;
        n
    }
}

pub fn case_neighbour_of_an_argument() -> u32 {
    let mut a: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut a as *mut u32;
    unsafe { both(&mut *p.add(1), p); }
    a[0]
}

// The read may be one of `r` itself, so `r` may still write.
pub fn case_read_through_the_number() -> u32 {
    let mut x: u32 = 1;
    let p: *mut u32 = &raw mut x;
    unsafe {
        let r: &mut u32 = &mut *p;
        *r = 2;
        let _k: usize = &raw mut *r as usize;
        let n: usize = p as usize;
        let old: u32 = *(n as *const u32);
        *r += old;
    }
    x
}
