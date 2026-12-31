// Values without bytes, written by functions of the library where nothing may be written.
use std::ptr;

static G: [u8; 3] = [97, 98, 99];

pub fn case_write() -> u64 {
    unsafe {
        let p: *mut [u8; 0] = (&raw const G) as *mut [u8; 0];
        p.write([]);
        1
    }
}

pub fn case_replace() -> u64 {
    unsafe {
        let p: *mut [u8; 0] = "abc".as_ptr() as *mut [u8; 0];
        let _x: [u8; 0] = p.replace([]);
        1
    }
}

pub fn case_swap() -> u64 {
    unsafe {
        let r: &'static [u8; 3] = &[97, 98, 99];
        let p: *mut [u8; 0] = r.as_ptr() as *mut [u8; 0];
        let mut a: [u8; 0] = [];
        ptr::swap(p, &raw mut a);
        1
    }
}

pub fn case_unit() -> u64 {
    unsafe {
        let p: *mut () = (&raw const G) as *mut ();
        p.write(());
        1
    }
}

pub fn case_write_unaligned() -> u64 {
    unsafe {
        let p: *mut () = (&raw const G) as *mut ();
        p.write_unaligned(());
        1
    }
}

pub fn case_assignment() -> u64 {
    unsafe {
        let p: *mut [u8; 0] = (&raw const G) as *mut [u8; 0];
        *p = [];
        1
    }
}
