// A slice of no elements may start anywhere, if the pointer is aligned and not null.
pub fn case_before_the_storage() -> usize {
    let x: u32 = 1;
    let p: *const u32 = &raw const x;
    let s: &[u32] = unsafe { std::slice::from_raw_parts(p.wrapping_sub(1), 0) };
    s.len()
}

pub fn case_behind_the_storage() -> usize {
    let mut x: u32 = 1;
    let p: *mut u32 = &raw mut x;
    let s: &mut [u32] = unsafe { std::slice::from_raw_parts_mut(p.wrapping_add(5), 0) };
    s.len()
}

pub fn case_unit() -> usize {
    let x: u32 = 1;
    let p: *const u32 = &raw const x;
    unsafe {
        let r: &() = &*(p.wrapping_add(5) as *const ());
        *r;
        (p.wrapping_sub(5) as *const [u32; 0]).read().len()
    }
}

pub fn case_copy_of_nothing() -> u32 {
    let mut x: u32 = 1;
    let p: *mut u32 = &raw mut x;
    unsafe {
        std::ptr::copy_nonoverlapping(p.wrapping_add(5), p.wrapping_sub(5), 0);
        p.wrapping_add(7).write_bytes(1, 0);
    }
    x
}
