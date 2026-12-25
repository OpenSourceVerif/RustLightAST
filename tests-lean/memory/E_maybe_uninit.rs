// E. MaybeUninit

use std::mem::MaybeUninit;

struct P {
    x: i32,
    y: i32,
}

pub fn case_write() -> i32 {
    let mut m: MaybeUninit<i32> = MaybeUninit::uninit();
    m.write(5);
    unsafe { m.assume_init() }
}

pub fn case_field_by_field() -> i32 {
    let mut m: MaybeUninit<P> = MaybeUninit::uninit();
    let p: *mut P = m.as_mut_ptr();
    unsafe {
        (*p).y = 2;
        (*p).x = 1;
        let s: P = m.assume_init();
        s.x * 10 + s.y
    }
}

pub fn case_array() -> i32 {
    let mut m: MaybeUninit<[i32; 3]> = MaybeUninit::uninit();
    let p: *mut i32 = m.as_mut_ptr() as *mut i32;
    let mut i: usize = 0;
    unsafe {
        while i < 3 {
            p.add(i).write(7);
            i += 1;
        }
        let a: [i32; 3] = m.assume_init();
        a[0] * 100 + a[1] * 10 + a[2]
    }
}
