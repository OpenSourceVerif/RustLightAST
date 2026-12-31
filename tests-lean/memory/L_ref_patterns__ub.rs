// L. `ref` and `ref mut` make references: they obey the rules of the other ones

// expect: ub alias
pub fn case_write_under_ref() -> u32 {
    let mut x = Some(3);
    let p = &raw mut x;
    if let Some(ref y) = x {
        unsafe { *p = Some(4) };
        return *y;
    }
    0
}

// expect: ub alias
pub fn case_two_ref_mut() -> u32 {
    let mut x = (1, 2);
    let p = &raw mut x;
    unsafe {
        let (ref mut a, _) = *p;
        let (ref mut b, _) = *p;
        *a += 1;
        *b += 1;
        *a
    }
}

// expect: ub align
pub fn case_ref_of_unaligned() -> u32 {
    #[repr(align(4))]
    struct Bytes([u8; 12]);
    let b = Bytes([0; 12]);
    let p = &raw const b as *const u8;
    unsafe {
        let (ref x, _) = *(p.add(1) as *const (u32, u32));
        let _ = x;
    }
    0
}

// expect: ub dangling
pub fn case_ref_after_the_end() -> u32 {
    let p: *const u32;
    {
        let ref x = 5;
        let y = *x;
        let ref z = y;
        p = z;
    }
    unsafe { *p }
}
