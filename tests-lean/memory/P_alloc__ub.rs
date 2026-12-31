// P. wrong uses of blocks and layouts

use std::alloc::{Layout, alloc, alloc_zeroed, dealloc, realloc};

// expect: ub free
pub fn case_other_size() {
    unsafe {
        let p: *mut u8 = alloc(Layout::from_size_align(8, 4).unwrap());
        dealloc(p, Layout::from_size_align(4, 4).unwrap());
    }
}

// expect: ub free
pub fn case_other_alignment() {
    unsafe {
        let p: *mut u8 = alloc(Layout::from_size_align(8, 8).unwrap());
        dealloc(p, Layout::from_size_align(8, 4).unwrap());
    }
}

// expect: ub free
pub fn case_other_type() {
    unsafe {
        let p: *mut u8 = alloc(Layout::new::<(u8, u32)>());
        dealloc(p, Layout::new::<[u8; 8]>());
    }
}

// The box would free it with the layout of its type.
// expect: ub free
pub fn case_box_with_another_layout() {
    unsafe {
        let p: *mut u32 = alloc_zeroed(Layout::from_size_align(8, 4).unwrap()) as *mut u32;
        drop(Box::from_raw(p));
    }
}

// expect: ub free
pub fn case_twice_after_realloc() {
    unsafe {
        let l: Layout = Layout::from_size_align(4, 4).unwrap();
        let p: *mut u8 = alloc(l);
        let q: *mut u8 = realloc(p, l, 8);
        dealloc(q, Layout::from_size_align(8, 4).unwrap());
        dealloc(q, Layout::from_size_align(8, 4).unwrap());
    }
}

// expect: ub free
pub fn case_old_size_after_realloc() {
    unsafe {
        let l: Layout = Layout::from_size_align(4, 4).unwrap();
        let p: *mut u8 = alloc(l);
        let q: *mut u8 = realloc(p, l, 8);
        dealloc(q, l);
    }
}

// expect: ub free
pub fn case_realloc_with_another_layout() {
    unsafe {
        let p: *mut u8 = alloc(Layout::from_size_align(8, 4).unwrap());
        realloc(p, Layout::from_size_align(4, 4).unwrap(), 16);
    }
}

// expect: ub free
pub fn case_variable() {
    let mut x: i32 = 5;
    unsafe {
        dealloc(&raw mut x as *mut u8, Layout::new::<i32>());
    }
}

// The old pointer is dead even if the block did not move.
// expect: ub dangling
pub fn case_read_after_realloc() -> u32 {
    unsafe {
        let l: Layout = Layout::from_size_align(4, 4).unwrap();
        let p: *mut u32 = alloc_zeroed(l) as *mut u32;
        realloc(p as *mut u8, l, 8);
        *p
    }
}

// expect: ub dangling
pub fn case_write_after_dealloc() {
    unsafe {
        let l: Layout = Layout::new::<u64>();
        let p: *mut u8 = alloc(l);
        dealloc(p, l);
        *p.add(7) = 1;
    }
}

// expect: ub uninit
pub fn case_only_the_first_byte_written() -> u8 {
    unsafe {
        let p: *mut u8 = alloc(Layout::from_size_align(8, 4).unwrap());
        *p = 1;
        *p.add(1)
    }
}

// expect: ub uninit
pub fn case_new_part_after_realloc() -> u32 {
    unsafe {
        let l: Layout = Layout::from_size_align(4, 4).unwrap();
        let p: *mut u8 = alloc_zeroed(l);
        let q: *mut u32 = realloc(p, l, 8) as *mut u32;
        *q + *q.add(1)
    }
}

// The assignment drops what was there before, but nothing was.
// expect: ub uninit
pub fn case_assignment_drops_the_old_value() {
    unsafe {
        let p: *mut Box<i32> = alloc(Layout::new::<Box<i32>>()) as *mut Box<i32>;
        *p = Box::new(5);
    }
}

// expect: ub bounds
pub fn case_behind_the_block() {
    unsafe {
        let p: *mut u8 = alloc(Layout::from_size_align(6, 4).unwrap());
        *(p as *mut u32).add(1) = 1;
    }
}

// expect: ub bounds
pub fn case_behind_the_smaller_block() -> u32 {
    unsafe {
        let l: Layout = Layout::from_size_align(8, 4).unwrap();
        let p: *mut u8 = alloc_zeroed(l);
        let q: *mut u32 = realloc(p, l, 4) as *mut u32;
        *q.add(1)
    }
}
