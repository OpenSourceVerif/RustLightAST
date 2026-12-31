// A block with an owner of another type, and a reference from before
use std::alloc::{alloc, dealloc, Layout};

// expect: ub alias
pub fn case_vec_kept_reference() -> u32 {
    unsafe {
        let p: *mut u32 = alloc(Layout::array::<u32>(2).unwrap()) as *mut u32;
        p.write(1);
        p.add(1).write(1);
        let r: *mut u32 = &raw mut *(&mut *p);
        *r = 5;
        let mut v: Vec<u32> = Vec::from_raw_parts(p, 2, 2);
        v[0] = 3;
        let x: u32 = *r;
        x + v[0]
    }
}
