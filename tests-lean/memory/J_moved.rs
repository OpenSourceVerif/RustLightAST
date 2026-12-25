// J. a reference or a box that was moved is made again; what is allowed after that

struct Holder<'a> {
    r: &'a mut i32,
}

fn free(b: Box<i32>) -> i32 {
    let x: i32 = *b;
    drop(b);
    x
}

fn free_through_pointer(p: *mut i32) -> i32 {
    unsafe { *Box::from_raw(p) }
}

pub fn case_pointer_reads_after_the_move() -> i32 {
    let mut b: Box<i32> = Box::new(1);
    let p: *mut i32 = &raw mut *b;
    let c: Box<i32> = b;
    let x: i32 = unsafe { *p };
    x * 10 + *c
}

pub fn case_pointer_reads_after_a_write() -> i32 {
    let mut x: i32 = 0;
    let r: &mut i32 = &mut x;
    let p: *mut i32 = &raw mut *r;
    let q = r;
    *q = 2;
    unsafe { *p }
}

// Without a move the pointer and the box are used in turn.
pub fn case_box_not_moved() -> i32 {
    let mut b: Box<i32> = Box::new(1);
    let p: *mut i32 = &raw mut *b;
    *b = 3;
    unsafe {
        *p += 1;
    }
    *b
}

// Only the outer box is made again.
pub fn case_box_in_a_box() -> i32 {
    let mut b: Box<Box<i32>> = Box::new(Box::new(1));
    let p: *mut i32 = &raw mut **b;
    let c: Box<Box<i32>> = b;
    unsafe {
        *p = 2;
    }
    **c
}

// A `Vec` is not a reference to its elements.
pub fn case_vec() -> i32 {
    let mut v: Vec<i32> = vec![1, 2];
    let p: *mut i32 = v.as_mut_ptr();
    let w: Vec<i32> = v;
    unsafe {
        *p = 7;
    }
    w[0] * 10 + w[1]
}

pub fn case_struct() -> i32 {
    let mut x: i32 = 1;
    let h = Holder { r: &mut x };
    *h.r = 2;
    let i = h;
    *i.r += 3;
    x
}

// The argument is a box: the function may free it.
pub fn case_freed_by_the_function() -> i32 {
    free(Box::new(5))
}

pub fn case_freed_through_a_pointer() -> i32 {
    let p: *mut i32 = Box::into_raw(Box::new(5));
    let r: &mut i32 = unsafe { &mut *p };
    *r += 1;
    free_through_pointer(r)
}

pub fn case_value_with_two_boxes() -> i32 {
    let b: Box<i32> = Box::new(1);
    let c: Box<i32> = unsafe { std::ptr::read(&b) };
    let x: i32 = *b * 10 + *c;
    std::mem::forget(c);
    x
}
