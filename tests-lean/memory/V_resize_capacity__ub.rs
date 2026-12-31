// Behind the capacity that `resize` gives.
// expect: ub bounds
pub fn case_write_beyond() -> u64 {
    unsafe {
        let mut v: Vec<u16> = Vec::with_capacity(1);
        v.push(7);
        v.resize(6, 3);
        let p: *mut u16 = v.as_mut_ptr();
        *p.add(7) = 1;
        1
    }
}
