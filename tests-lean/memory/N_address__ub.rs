// N. numbers that are no pointers

// expect: ub null
pub fn case_without_provenance() -> i32 {
    let p: *const i32 = std::ptr::without_provenance(64);
    unsafe { *p }
}

// The number is the right one, but it is only a number.
// expect: ub null
pub fn case_address_without_provenance() -> i32 {
    let x: i32 = 5;
    let p: *const i32 = &x;
    let q: *const i32 = std::ptr::without_provenance(p.addr());
    unsafe { *q }
}

// `addr` gives the number, but does not allow to use it for a pointer.
// expect: ub null
pub fn case_addr_and_back() -> i32 {
    let x: i32 = 5;
    let p: *const i32 = &x;
    let q: *const i32 = p.addr() as *const i32;
    unsafe { *q }
}

// expect: ub null
pub fn case_dangling() -> i32 {
    let p: *const i32 = std::ptr::dangling();
    unsafe { *p }
}

// expect: ub null
pub fn case_reference_from_dangling() {
    let p: *const i32 = std::ptr::dangling();
    let _r: &i32 = unsafe { &*p };
}

// expect: ub null
pub fn case_slice_from_dangling() -> usize {
    let s: &[u32] = unsafe { std::slice::from_raw_parts(std::ptr::dangling(), 1) };
    s.len()
}

// expect: ub null
pub fn case_add_without_an_object() -> bool {
    let p: *const i32 = std::ptr::without_provenance(64);
    let q: *const i32 = unsafe { p.add(1) };
    q.is_null()
}

// expect: ub dangling
pub fn case_with_addr_after_free() -> i32 {
    let p: *mut i32 = Box::into_raw(Box::new(5));
    let n: usize = p.addr();
    unsafe {
        drop(Box::from_raw(p));
        *p.with_addr(n)
    }
}

// expect: ub null
pub fn case_number_after_free() -> i32 {
    let p: *mut i32 = Box::into_raw(Box::new(5));
    let n: usize = p as usize;
    unsafe {
        drop(Box::from_raw(p));
        *(n as *const i32)
    }
}

// No object has this address, so the number is not one of a pointer.
// expect: ub null
pub fn case_number_behind_the_end() -> i32 {
    let a: [i32; 2] = [1, 2];
    let n: usize = &raw const a as usize;
    unsafe { *((n + 8) as *const i32) }
}

// expect: ub bounds
pub fn case_number_partly_behind_the_end() -> u32 {
    let a: [u16; 2] = [1, 2];
    let n: usize = &raw const a as usize;
    unsafe { ((n + 2) as *const u32).read_unaligned() }
}

// expect: ub bounds
pub fn case_add_too_much_after_the_round_trip() -> bool {
    let a: [i32; 2] = [1, 2];
    let n: usize = &raw const a as usize;
    let p: *const i32 = n as *const i32;
    let q: *const i32 = unsafe { p.add(3) };
    q.is_null()
}

// expect: ub bounds
pub fn case_map_addr_behind_the_end() -> i32 {
    let a: [i32; 2] = [1, 2];
    let p: *const i32 = &raw const a as *const i32;
    unsafe { *p.map_addr(|n| n + 8) }
}

// expect: ub bounds
pub fn case_wrapping_before_the_start() -> i32 {
    let a: [i32; 2] = [1, 2];
    let p: *const i32 = &raw const a as *const i32;
    unsafe { *p.wrapping_sub(1) }
}

// The address is the one of y, but the pointer belongs to x.
// expect: ub bounds
pub fn case_address_of_another_object() -> i32 {
    let x: i32 = 1;
    let y: i32 = 2;
    let p: *const i32 = &x;
    let q: *const i32 = &y;
    let r: *const i32 = p.with_addr(q.addr());
    unsafe { *r }
}

// expect: ub bounds
pub fn case_wrapping_to_another_object() -> i32 {
    let x: i32 = 1;
    let y: i32 = 2;
    let p: *const u8 = &raw const x as *const u8;
    let q: *const u8 = &raw const y as *const u8;
    let distance: isize = q as isize - p as isize;
    unsafe { *(p.wrapping_offset(distance) as *const i32) }
}

// expect: ub bounds
pub fn case_byte_add_too_much() -> bool {
    let x: u32 = 1;
    let p: *const u32 = &x;
    let q: *const u32 = unsafe { p.byte_add(5) };
    q.is_null()
}

// expect: ub bounds
pub fn case_byte_sub_too_much() -> bool {
    let x: u32 = 1;
    let p: *const u32 = &x;
    let q: *const u32 = unsafe { p.byte_sub(1) };
    q.is_null()
}

// expect: ub bounds
pub fn case_byte_distance_of_two_objects() -> isize {
    let x: u32 = 1;
    let y: u32 = 1;
    let p: *const u32 = &x;
    let q: *const u32 = &y;
    unsafe { p.byte_offset_from(q) }
}

// The tag is still in the address.
// expect: ub bounds
pub fn case_tag_not_removed() -> u8 {
    let x: u64 = 1;
    let p: *const u64 = &x;
    let tagged: *const u64 = p.map_addr(|n| n | 1);
    let a: [u8; 8] = unsafe { *(tagged as *const [u8; 8]) };
    a[0]
}
