// References made from numbers that no exposed pointer allows.
fn both(a: &mut u32, p: *mut u32) -> u32 { *a = 5; unsafe { *p }  }

fn number(a: &mut u32, n: usize) -> u32 { *a = 5; unsafe { *(n as *const u32) } }

// expect: ub alias
pub fn case_two_same() -> u32 {
    let mut x = 1u32;
    let n = &raw mut x as usize;
    unsafe {
        let a = &mut *(n as *mut u32);
        let b = &mut *(n as *mut u32);
        *a += 10;
        *b += 20;
    }
    x
}

// expect: ub alias
pub fn case_first_then_second() -> u32 {
    let mut x = 1u32;
    let n = &raw mut x as usize;
    unsafe {
        let a = &mut *(n as *mut u32);
        let _m = a as *mut u32 as usize;
        let b = &mut *(n as *mut u32);
        *b += 20;
        *a += 10;
        *b += 20;
    }
    x
}

// expect: ub alias
pub fn case_guarded() -> u32 {
    let mut x = 1u32;
    let p = &raw mut x;
    let n = p as usize;
    unsafe { both(&mut *(n as *mut u32), p) }
}

// expect: ub alias
pub fn case_guarded_number() -> u32 {
    let mut x = 1u32;
    let p = &raw mut x;
    let n = p as usize;
    unsafe { number(&mut *(n as *mut u32), n) }
}

// expect: ub alias
pub fn case_shared_then_written() -> u32 {
    let mut x = 1u32;
    let p = &raw mut x;
    let n = p as usize;
    unsafe {
        let r = &*(n as *const u32);
        *p = 2;
        *r
    }
}

// expect: ub alias
pub fn case_older_reference() -> u32 {
    let mut x = 1u32;
    let r = &mut x;
    let n = r as *mut u32 as usize;
    unsafe {
        let a = &mut *(n as *mut u32);
        *a = 2;
        *r = 3;
        *a
    }
}
