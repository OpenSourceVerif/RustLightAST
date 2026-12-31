// References made from numbers: which of the exposed pointers they were made from is not known, so what is allowed for one of them is allowed.
use std::cell::Cell;

fn exposes(a: &mut u32) -> usize { *a = 5; a as *mut u32 as usize }

fn exposes_and_uses(a: &mut u32) -> u32 {
    *a = 5;
    let n = a as *mut u32 as usize;
    unsafe { let b = &mut *(n as *mut u32); *b += 1; *b }
}

pub fn case_chain() -> u32 {
    let mut x = 0u32;
    let mut n = &raw mut x as usize;
    for i in 0..40 {
        unsafe {
            let r = &mut *(n as *mut u32);
            *r += i;
            n = r as *mut u32 as usize;
        }
    }
    x
}

pub fn case_two_owners() -> u32 {
    let mut x = [1u32, 2, 3];
    let p = &raw mut x as *mut u32;
    let n = p as usize;
    unsafe {
        let a = &mut *(n as *mut u32);
        let b = &mut *((n + 4) as *mut u32);
        *a += 10;
        *b += 20;
        *p.add(2) += 30;
        *a += 100;
        *b += 200;
    }
    x[0] * 1000000 + x[1] * 1000 + x[2]
}

pub fn case_child_of_first() -> u32 {
    let mut x = 1u32;
    let n = &raw mut x as usize;
    unsafe {
        let a = &mut *(n as *mut u32);
        let _m = a as *mut u32 as usize;
        let b = &mut *(n as *mut u32);
        *b += 20;
        *a += 10;
    }
    x
}

pub fn case_guarded_exposed() -> u32 {
    let mut x = 1u32;
    let n = &raw mut x as usize;
    unsafe {
        let m = exposes(&mut *(n as *mut u32));
        *(m as *mut u32) += 1;
        *(n as *mut u32) += 1;
    }
    x
}

pub fn case_child_in_call() -> u32 {
    let mut x = 1u32;
    let n = &raw mut x as usize;
    let r = unsafe { exposes_and_uses(&mut *(n as *mut u32)) };
    r * 10 + x
}

pub fn case_shared_many() -> u32 {
    let x = [1u32, 2, 3, 4];
    let n = &raw const x as usize;
    let mut s = 0;
    for i in 0..200usize {
        let r = unsafe { &*((n + 4 * (i % 4)) as *const u32) };
        s += *r;
    }
    s
}

pub fn case_cell() -> u32 {
    let x = Cell::new(1u32);
    let n = &raw const x as usize;
    unsafe {
        let r = &*(n as *const Cell<u32>);
        let s = &*(n as *const Cell<u32>);
        r.set(2);
        s.set(s.get() + 1);
        x.set(x.get() + 1);
        r.get()
    }
}

pub fn case_boxed_nodes() -> u32 {
    struct Node { v: u32, next: usize }
    let mut head = 0usize;
    for v in 0..10 { head = Box::into_raw(Box::new(Node { v, next: head })) as usize; }
    let mut sum = 0;
    let mut at = head;
    while at != 0 { let n = unsafe { &mut *(at as *mut Node) }; n.v += 1; sum = sum * 3 + n.v; at = n.next; }
    while head != 0 { let b = unsafe { Box::from_raw(head as *mut Node) }; head = b.next; }
    sum
}

pub fn case_exposed_later() -> u32 {
    let mut x = [1u32, 2];
    let p = &raw mut x as *mut u32;
    let n = p as usize;
    unsafe {
        let q = &mut *(p as *mut [u32; 2]);
        let a = &mut *(n as *mut u32);
        let _m = q as *mut [u32; 2] as usize;
        *a = 4;
        q[0] += 1;
        q[1] += 1;
    }
    x[0] * 10 + x[1]
}
