// A raw pointer into the content of an enum is a pointer to bytes: it stays one when the enum gets another variant.
#[derive(Clone, Copy)]
#[repr(u8)]
pub enum E { A(u8), B(u8, u8) }

#[repr(u8)]
pub enum F { A(u8), B(u32) }

#[repr(u8)]
pub enum G { A(u16, u8), B(u8, u16) }

// expect: u32 5
pub fn case_wrong_value() -> u32 {
    let mut x: F = F::B(1);
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe {
        let q: *mut u32 = p.add(4) as *mut u32;
        x = F::A(5);
        *q = 7;
        *p.add(1) as u32
    }
}

// expect: u32 3
pub fn case_wrong_value_of_a_match() -> u32 {
    let mut x: G = G::B(1, 2);
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe {
        let q: *mut u8 = p.add(1);
        x = G::A(3, 4);
        *q = 9;
        let y: u16 = match x { G::A(a, _) => a, G::B(_, b) => b };
        y as u32
    }
}

// expect: u8 7
pub fn case_smaller_variant() -> u8 {
    let mut x: E = E::B(1, 2);
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe {
        let q: *mut u8 = p.add(2);
        x = E::A(5);
        *q = 7;
        *q
    }
}

// expect: u8 7
pub fn case_none() -> u8 {
    let mut x: Option<u32> = Some(1);
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe {
        let q: *mut u32 = p.add(1);
        *q = 5;
        *p = 0;
        *q = 7;
        *q as u8
    }
}

// expect: u8 7
pub fn case_no_variant() -> u8 {
    let mut x: E = E::B(1, 2);
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe {
        let q: *mut u8 = p.add(2);
        *p = 90;
        *q = 7;
        *q
    }
}
