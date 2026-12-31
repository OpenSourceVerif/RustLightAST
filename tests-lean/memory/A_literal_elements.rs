// Elements of a byte string literal.
pub fn case_element_of_a_slice() -> u64 {
    unsafe {
        let r: &'static [u8] = b"abc";
        let p: *const u8 = &raw const (*r)[0];
        *p.add(1) as u64
    }
}

pub fn case_element_of_an_array() -> u64 {
    unsafe {
        let r: &'static [u8; 3] = b"abc";
        let p: *const u8 = &raw const (*r)[0];
        *p.add(1) as u64
    }
}

pub fn case_element_by_reference() -> u64 {
    unsafe {
        let r: &'static [u8] = b"abc";
        let p: *const u8 = &r[1];
        *p.sub(1) as u64
    }
}

pub fn case_element_of_as_bytes() -> u64 {
    unsafe {
        let r: &'static str = "abc";
        let p: *const u8 = &raw const r.as_bytes()[0];
        *p.add(1) as u64
    }
}

pub fn case_as_ptr() -> u64 {
    unsafe {
        let r: &'static [u8] = b"abc";
        let p: *const u8 = r.as_ptr();
        *p.add(1) as u64
    }
}

pub fn case_two_elements_compared() -> u64 {
    unsafe {
        let r: &'static [u8] = b"abc";
        let p: *const u8 = &raw const (*r)[2];
        let q: *const u8 = &raw const (*r)[0];
        p.offset_from(q) as u64
    }
}

pub fn case_element_cast() -> u64 {
    unsafe {
        let r: &'static [u8; 3] = b"abc";
        let p: *const u8 = &raw const (*r)[0];
        (p as *const u16).read_unaligned() as u64
    }
}

pub fn case_element_through_another_type() -> u64 {
    unsafe {
        let r: &'static [u8; 3] = b"abc";
        let p: *const [u32; 2] = (&raw const (*r)[2]) as *const [u32; 2];
        *(p as *const u8) as u64
    }
}
