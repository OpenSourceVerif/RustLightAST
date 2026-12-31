// A read, a write or a borrow of a value without bytes is no access.
pub enum One { A }

#[repr(C)]
pub struct S { a: u32, u: () }

pub fn case_write_through_shared() -> u32 {
    let mut x: S = S { a: 1, u: () };
    unsafe {
        let r: &S = &*(&raw const x);
        (&raw const r.u as *mut ()).write(());
        *(&raw const (*r).u as *mut ()) = ();
        r.a
    }
}

pub fn case_empty_array() -> usize {
    let mut x: [i16; 0] = [];
    unsafe {
        let r: &[i16; 0] = &*(&raw const x);
        let q: &mut [i16; 0] = &mut *(&raw const *r as *mut [i16; 0]);
        *q = [];
        r.len()
    }
}

pub fn case_reference_after_a_write() -> u32 {
    let mut x: S = S { a: 1, u: () };
    let p: *mut S = &raw mut x;
    unsafe {
        let r: &() = &*(&raw const (*p).u);
        *p = S { a: 2, u: () };
        *r;
        (*p).a
    }
}

fn argument(r: &S, p: *mut ()) -> u32 { unsafe { *p = (); } r.a }

pub fn case_argument() -> u32 {
    let mut x: S = S { a: 1, u: () };
    let p: *mut S = &raw mut x;
    unsafe { argument(&*p, &raw mut (*p).u) }
}

// The tag allows nothing any more.
pub fn case_dead_tag() -> u32 {
    let mut a: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut a as *mut u32;
    unsafe {
        let q: *mut u32 = &raw mut *(&mut *p);
        *(p as *mut [u32; 2]) = [5, 6];
        let r: &mut u32 = &mut *p.add(1);
        (q.wrapping_add(1) as *mut One).write(One::A);
        *r + a[0]
    }
}

pub fn case_dead_tag_reference() -> u32 {
    let mut a: [u32; 2] = [1, 2];
    let p: *mut [u32; 2] = &raw mut a;
    unsafe {
        let q: *mut [u32; 2] = &raw mut *(&mut *p);
        *p = [5, 6];
        let r: &mut [u32; 2] = &mut *p;
        let e: &mut [u32; 0] = &mut *(q as *mut [u32; 0]);
        r[0] + e.len() as u32
    }
}

// expect: bool true
pub fn case_address_of_a_box() -> bool {
    let p: *mut [u64; 0] = Box::into_raw(Box::new([]));
    p as usize == 8
}
