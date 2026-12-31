// A closure in a `Box<dyn FnMut()>` has captured a value of which only some bytes are written.

use std::mem::MaybeUninit;

pub fn case_dyn_fnmut() -> u64 {
    unsafe {
        let mut h = 0u64;
        let mut x: MaybeUninit<u64> = MaybeUninit::uninit();
        *(x.as_mut_ptr() as *mut u8).add(7) = 1;
        let mut f: Box<dyn FnMut() -> u64> = Box::new(move || {
            &raw mut x;
            h += 1;
            h
        });
        f()
    }
}

pub fn case_dyn_fnmut_u16() -> u64 {
    unsafe {
        let mut h = 0u64;
        let mut x: MaybeUninit<u16> = MaybeUninit::uninit();
        *(x.as_mut_ptr() as *mut u8).add(1) = 1;
        let mut f: Box<dyn FnMut() -> u64> = Box::new(move || {
            &raw mut x;
            h += 1;
            h
        });
        f()
    }
}

pub fn case_dyn_fn() -> u64 {
    unsafe {
        let h = 2u64;
        let mut x: MaybeUninit<u64> = MaybeUninit::uninit();
        *(x.as_mut_ptr() as *mut u8).add(7) = 1;
        let f: Box<dyn Fn() -> u64> = Box::new(move || {
            &raw const x;
            h
        });
        f()
    }
}

pub fn case_dyn_fnonce() -> u64 {
    unsafe {
        let h = 2u64;
        let mut x: MaybeUninit<u64> = MaybeUninit::uninit();
        *(x.as_mut_ptr() as *mut u8).add(7) = 1;
        let f: Box<dyn FnOnce() -> u64> = Box::new(move || {
            &raw const x;
            h
        });
        f()
    }
}

pub fn case_reference_to_dyn() -> u64 {
    unsafe {
        let mut h = 0u64;
        let mut x: MaybeUninit<u64> = MaybeUninit::uninit();
        *(x.as_mut_ptr() as *mut u8).add(7) = 1;
        let mut f = move || {
            &raw mut x;
            h += 1;
            h
        };
        let g: &mut dyn FnMut() -> u64 = &mut f;
        g()
    }
}

pub fn case_box_of_closure() -> u64 {
    unsafe {
        let h = 2u64;
        let mut x: MaybeUninit<u64> = MaybeUninit::uninit();
        *(x.as_mut_ptr() as *mut u8).add(7) = 1;
        let f = Box::new(move || {
            &raw const x;
            h
        });
        f()
    }
}

pub fn case_reads_the_byte() -> u64 {
    unsafe {
        let mut h = 0u64;
        let mut x: MaybeUninit<u64> = MaybeUninit::uninit();
        *(x.as_mut_ptr() as *mut u8).add(7) = 5;
        let mut f: Box<dyn FnMut() -> u64> = Box::new(move || {
            h += 1;
            h + *(&raw mut x as *mut u8).add(7) as u64
        });
        f()
    }
}

pub fn case_not_boxed() -> u64 {
    unsafe {
        let mut h = 0u64;
        let mut x: MaybeUninit<u64> = MaybeUninit::uninit();
        *(x.as_mut_ptr() as *mut u8).add(7) = 1;
        let mut f = move || {
            &raw mut x;
            h += 1;
            h
        };
        f()
    }
}

pub fn case_one_capture() -> u64 {
    unsafe {
        let mut x: MaybeUninit<u64> = MaybeUninit::uninit();
        *(x.as_mut_ptr() as *mut u8).add(7) = 1;
        let mut f: Box<dyn FnMut() -> u64> = Box::new(move || {
            &raw mut x;
            1
        });
        f()
    }
}

pub fn case_array() -> u64 {
    unsafe {
        let mut h = 0u64;
        let mut x: MaybeUninit<[u8; 8]> = MaybeUninit::uninit();
        *(x.as_mut_ptr() as *mut u8).add(7) = 1;
        let mut f: Box<dyn FnMut() -> u64> = Box::new(move || {
            &raw mut x;
            h += 1;
            h
        });
        f()
    }
}
