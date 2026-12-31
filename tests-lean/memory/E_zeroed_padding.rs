// The bytes between the fields of a zeroed block are zero, too.
#[repr(C)]
pub struct S {
    a: u8,
    b: u32,
}

pub fn case_box() -> u64 {
    unsafe {
        let p: *mut S = Box::into_raw(Box::<S>::new_zeroed()) as *mut S;
        let x: u8 = *(p as *const u8).add(1);
        drop(Box::from_raw(p));
        x as u64
    }
}

pub fn case_assumed() -> u64 {
    unsafe {
        let b: Box<(u8, u32)> = Box::<(u8, u32)>::new_zeroed().assume_init();
        let q: *const u8 = &raw const *b as *const u8;
        let mut h: u64 = 0;
        for i in 0..8 {
            h += *q.add(i) as u64;
        }
        h
    }
}

pub fn case_slice() -> u64 {
    unsafe {
        let p: *mut S = Box::into_raw(Box::<[S]>::new_zeroed_slice(1)) as *mut S;
        let x: u8 = *(p as *const u8).add(1);
        drop(Box::from_raw(p));
        x as u64
    }
}
