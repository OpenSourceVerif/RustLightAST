// A Box without bytes has no storage that could be used for something else.
pub enum E { A }

// expect: ub null
pub fn case_offset_through_a_reference() -> u8 {
    let p: *mut E = Box::into_raw(Box::new(E::A));
    unsafe {
        let r: &mut E = &mut *p;
        let _q: *mut u8 = (&raw mut *r as *mut u8).offset(-1);
    }
    1
}
