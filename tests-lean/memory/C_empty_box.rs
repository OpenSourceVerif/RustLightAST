// Pointers to a Box without bytes: all are the same number.
pub enum E { A }

// expect: usize 0
pub fn case_reference() -> usize {
    let mut b: Box<()> = Box::new(());
    unsafe {
        let r: &() = &*(&raw mut *b);
        (&raw mut *b as *mut u8).byte_offset_from(&raw const *r as *const u8) as usize
    }
}

// expect: usize 0
pub fn case_raw() -> usize {
    let b: *mut () = Box::into_raw(Box::new(()));
    unsafe { (b as *mut u8).offset_from(b as *const u8) as usize }
}

// expect: bool true
pub fn case_equal() -> bool {
    let mut b: Box<E> = Box::new(E::A);
    unsafe {
        let r: &mut E = &mut *(&raw mut *b);
        std::ptr::eq(&raw mut *r as *mut u8, (&raw mut *b).cast::<u8>())
    }
}
