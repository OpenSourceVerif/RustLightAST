// C. Box::into_raw and Box::from_raw

struct P {
    x: i32,
    b: Box<i32>,
}

pub fn case_struct() -> i32 {
    let p: *mut P = Box::into_raw(Box::new(P {
        x: 1,
        b: Box::new(2),
    }));
    unsafe {
        *(*p).b = 7;
        (*p).x = 3;
        let s: P = *Box::from_raw(p);
        s.x * 10 + *s.b
    }
}

// The address of the block stays when the box moves.
pub fn case_box_moves() -> i32 {
    let mut a: Box<i32> = Box::new(5);
    let p: *mut i32 = &raw mut *a;
    let b: Box<i32> = a;
    let n: i32 = unsafe { *p };
    n + *b
}
