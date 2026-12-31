// A read of an enum: the bytes that tell the variant are none of its variants, or the content is not there.
#[repr(u8)]
#[derive(Clone, Copy)]
pub enum F { A = 1, B(u32) }

#[derive(Clone, Copy)]
pub enum E { A([i8; 5]), B(u8, u64) }

// expect: ub invalid
pub fn case_repr() -> u8 {
    let mut x: F = F::B(1);
    let p: *mut F = &raw mut x;
    unsafe { *(p as *mut u8) = 255; let _y: F = *p; }
    1
}

// expect: ub invalid
pub fn case_first_variant() -> u8 {
    let mut x: E = E::A([1; 5]);
    let p: *mut E = &raw mut x;
    unsafe { *(p as *mut u8) = 255; let _y: E = std::ptr::read(p); }
    1
}

// expect: ub uninit
pub fn case_other_variant() -> u8 {
    let mut x: E = E::A([1; 5]);
    let p: *mut E = &raw mut x;
    unsafe { *(p as *mut u8) = 1; let _y: E = *p; }
    1
}

// The variant with the `bool` has no number of its own: 2 and 4 are the other two, and 3 is none.
#[derive(Clone, Copy)]
pub enum N { A, B(bool), C }

fn variant(p: *const N) -> u32 {
    unsafe {
        match *p { N::A => 1, N::B(_) => 2, N::C => 3 }
    }
}

// expect: ub invalid
pub fn case_number_of_the_largest() -> u32 {
    let x = 3u8;
    variant(&raw const x as *const N)
}

// expect: ub invalid
pub fn case_number_too_large() -> u32 {
    let x = 5u8;
    variant(&raw const x as *const N)
}

#[derive(Clone, Copy)]
#[repr(u8)]
pub enum U { A = 1, B(u32) = 2 }

// expect: ub invalid
pub fn case_behind_reference() -> u32 {
    let mut x = U::B(4);
    let r = &mut x;
    unsafe { *(r as *mut U as *mut u8) = 9; }
    match r { U::A => 1, U::B(n) => *n }
}
