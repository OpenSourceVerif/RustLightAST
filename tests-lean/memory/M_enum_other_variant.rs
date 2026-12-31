// Pointers into an enum that gets another variant.
#[repr(i16)] pub enum G { A(u8), B(i64) }

pub fn case_first_field() -> u32 {
    let mut x: G = G::A(1);
    let p: *mut G = &raw mut x;
    unsafe {
        let r: &mut u8 = match &mut *p { G::A(a) => a, _ => panic!() };
        let at: usize = (&raw mut *r as usize) - (p as usize);
        *(p as *mut u8).add(at) = 0; // disables `r` at its own byte
        *(p as *mut u8) = 1;
        *((&raw mut *r).add(8 - at) as *mut i64) = 5;
        1
    }
}

pub fn case_one_byte_is_right() -> u32 {
    let mut x: G = G::A(1);
    let p: *mut G = &raw mut x;
    unsafe {
        let r: &mut u8 = match &mut *p { G::A(a) => a, _ => panic!() };
        let at: usize = (&raw mut *r as usize) - (p as usize);
        *(p as *mut u8).add(at) = 0;
        *(p as *mut u8) = 1;
        *(&raw mut *r).add(8 - at) = 5;
        1
    }
}

#[repr(i16)] pub enum H { A(u8), B(i16, i64) }

// Both: 1
pub fn case_second_field_is_right() -> u32 {
    let mut x: H = H::A(1);
    let p: *mut H = &raw mut x;
    unsafe {
        let r: &mut u8 = match &mut *p { H::A(a) => a, _ => panic!() };
        let at: usize = (&raw mut *r as usize) - (p as usize);
        *(p as *mut u8).add(at) = 0;
        *(p as *mut u8) = 1;
        *((&raw mut *r).add(8 - at) as *mut i64) = 5;
        1
    }
}

pub fn case_same_variant_is_right() -> u32 {
    let mut x: G = G::A(1);
    let p: *mut G = &raw mut x;
    unsafe {
        let r: &mut u8 = match &mut *p { G::A(a) => a, _ => panic!() };
        let at: usize = (&raw mut *r as usize) - (p as usize);
        *(p as *mut u8).add(at) = 0;
        *((&raw mut *r).add(8 - at) as *mut i64) = 5;
        1
    }
}
