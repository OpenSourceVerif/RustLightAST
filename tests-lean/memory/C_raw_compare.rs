// C. comparison of pointers, null

fn find(a: &[i32], x: i32) -> *const i32 {
    let mut i: usize = 0;
    while i < a.len() {
        if a[i] == x {
            return &a[i];
        }
        i += 1;
    }
    std::ptr::null()
}

pub fn case_equal() -> bool {
    let x: i32 = 1;
    let p: *const i32 = &raw const x;
    let q: *const i32 = &x;
    p == q
}

pub fn case_order_in_an_array() -> bool {
    let a: [i32; 2] = [1, 2];
    let p: *const i32 = &raw const a[0];
    let q: *const i32 = &raw const a[1];
    p < q && q >= p
}

pub fn case_null() -> bool {
    let x: i32 = 1;
    let p: *const i32 = std::ptr::null();
    let q: *mut i32 = std::ptr::null_mut();
    let r: *const i32 = &raw const x;
    p.is_null() && q.is_null() && !r.is_null()
}

pub fn case_null_as_no_result() -> i32 {
    let a: [i32; 3] = [1, 2, 3];
    let p: *const i32 = find(&a, 2);
    let q: *const i32 = find(&a, 5);
    let n: i32 = if q.is_null() { 7 } else { 0 };
    unsafe { n * 10 + *p }
}

// Two references to equal values are not the same address.
pub fn case_ptr_eq() -> bool {
    let a: Box<i32> = Box::new(1);
    let b: Box<i32> = Box::new(1);
    let r: &i32 = &*a;
    std::ptr::eq(r, &*a) && !std::ptr::eq(r, &*b)
}
