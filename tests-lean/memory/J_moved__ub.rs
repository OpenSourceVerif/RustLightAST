// J. a reference or a box that was moved is made again: a raw pointer that was made
// from it before must not write any more

struct Holder<'a> {
    r: &'a mut i32,
}

struct Owner {
    b: Box<i32>,
}

fn same(b: Box<i32>) -> Box<i32> {
    b
}

fn write_beside_box(_b: Box<i32>, p: *mut i32) {
    unsafe {
        *p = 3;
    }
}

fn write_beside_struct(_h: Holder<'_>, p: *mut i32) {
    unsafe {
        *p = 3;
    }
}

fn free(r: &mut i32) {
    unsafe {
        drop(Box::from_raw(r));
    }
}

// expect: ub alias
pub fn case_reference() -> i32 {
    let mut x: i32 = 0;
    let r: &mut i32 = &mut x;
    let p: *mut i32 = &raw mut *r;
    let q = r;
    unsafe {
        *p = 1;
    }
    *q
}

// expect: ub alias
pub fn case_box() -> i32 {
    let mut b: Box<i32> = Box::new(1);
    let p: *mut i32 = &raw mut *b;
    let c: Box<i32> = b;
    unsafe {
        *p = 2;
    }
    *c
}

// The box is freed at the end, and that is a write.
// expect: ub alias
pub fn case_box_is_freed() -> i32 {
    let mut b: Box<i32> = Box::new(1);
    let p: *mut i32 = &raw mut *b;
    let mut c: Box<i32> = b;
    *c = 5;
    unsafe { *p }
}

// expect: ub alias
pub fn case_reference_in_a_struct() -> i32 {
    let mut x: i32 = 0;
    let h = Holder { r: &mut x };
    let p: *mut i32 = &raw mut *h.r;
    let i = h;
    unsafe {
        *p = 1;
    }
    *i.r
}

// expect: ub alias
pub fn case_box_in_a_struct() -> i32 {
    let mut o = Owner { b: Box::new(1) };
    let p: *mut i32 = &raw mut *o.b;
    let q = o;
    unsafe {
        *p = 2;
    }
    *q.b
}

// expect: ub alias
pub fn case_box_in_an_option() -> i32 {
    let mut b: Box<i32> = Box::new(1);
    let p: *mut i32 = &raw mut *b;
    let o: Option<Box<i32>> = Some(b);
    unsafe {
        *p = 2;
    }
    *o.unwrap()
}

// expect: ub alias
pub fn case_box_in_an_array() -> i32 {
    let mut a: [Box<i32>; 2] = [Box::new(1), Box::new(2)];
    let p: *mut i32 = &raw mut *a[1];
    let b: [Box<i32>; 2] = a;
    unsafe {
        *p = 7;
    }
    *b[1]
}

// expect: ub alias
pub fn case_returned() -> i32 {
    let mut b: Box<i32> = Box::new(1);
    let p: *mut i32 = &raw mut *b;
    let c: Box<i32> = same(b);
    unsafe {
        *p = 2;
    }
    *c
}

// expect: ub alias
pub fn case_box_from_raw() -> i32 {
    let p: *mut i32 = Box::into_raw(Box::new(1));
    let b: Box<i32> = unsafe { Box::from_raw(p) };
    unsafe {
        *p = 4;
    }
    *b
}

// Not used afterwards, but the argument is protected.
// expect: ub alias
pub fn case_box_as_argument() {
    let mut b: Box<i32> = Box::new(1);
    let p: *mut i32 = &raw mut *b;
    write_beside_box(b, p);
}

// expect: ub alias
pub fn case_struct_as_argument() {
    let mut x: i32 = 1;
    let p: *mut i32 = &raw mut x;
    let h = Holder { r: unsafe { &mut *p } };
    write_beside_struct(h, p);
}

// A reference that is an argument has to last until the function returns.
// expect: ub alias
pub fn case_argument_freed() {
    let p: *mut i32 = Box::into_raw(Box::new(1));
    unsafe {
        free(&mut *p);
    }
}

// The copy is a use.
// expect: ub alias
pub fn case_dead_reference_copied() -> i32 {
    let mut x: i32 = 1;
    let p: *mut i32 = &raw mut x;
    let r: &i32 = unsafe { &*p };
    unsafe {
        *p = 2;
    }
    let _q: &i32 = r;
    x
}
