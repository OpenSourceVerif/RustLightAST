// A range of an enum that is not within one field of the variant counts as the whole enum.
#[repr(u8)]
pub enum E { A(u32, u8), B }

// The reference covers all of the enum, but loses only the bytes 4..8. It is used for the padding.
pub fn case_payload_written_padding_used() -> u8 {
    let mut x: E = E::A(1, 2);
    let p: *mut E = &raw mut x;
    unsafe {
        let r: &mut E = &mut *p;
        *(p as *mut u32).add(1) = 5;
        let q: *mut u8 = &raw mut *r as *mut u8;
        *q.add(9) = 7;
        *(p as *mut u8).add(8)
    }
}

// The same, and it is used for a field together with the padding behind it.
pub fn case_field_and_padding() -> u32 {
    let mut x: E = E::A(1, 2);
    let p: *mut E = &raw mut x;
    unsafe {
        let r: &mut E = &mut *p;
        *(p as *mut u32).add(1) = 5;
        *(&raw mut *r as *mut u32).add(2) = 7;
        *(p as *mut u8).add(8) as u32
    }
}

// The bytes of a tag have states of their own.
pub fn case_bytes_of_a_tag() -> u32 {
    let mut x: Option<u32> = Some(1);
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe {
        let r: &mut u8 = &mut *p.add(1);
        *p.add(3) = 0;
        *r = 0;
    }
    x.unwrap()
}

// The tag and the fields do not touch each other.
pub fn case_tag_beside_a_field() -> u32 {
    let mut x: Option<u32> = Some(1);
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe {
        let r: &mut u32 = &mut *p.add(1);
        *p = 1;
        *r += 1;
    }
    x.unwrap()
}

fn two(r: &mut u32, tag: *mut u32) { *r += 1; unsafe { *tag = 1; } }

pub fn case_argument() -> u32 {
    let mut x: Option<u32> = Some(1);
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe { two(&mut *p.add(1), p); }
    x.unwrap()
}
