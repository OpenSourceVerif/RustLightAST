// References into an enum whose variant is changed by a write of bytes: they lead to the same bytes as before.
use std::cell::Cell;

#[repr(C, u8)]
enum E { A(u8, u8), B(u16), C(u32) }

#[repr(C, u8)]
enum N { X(E, u8), Y { a: [u8; 4], b: u32 } }

#[repr(C, u8)]
enum K { P(Cell<u8>, Cell<u8>), Q(Cell<u16>), R(u8, Cell<u8>) }

fn add(x: &mut u8, p: *mut u8) -> u8 { unsafe { *p = *x; } *x }

pub fn case_nested_inner() -> u32 {
    let mut n = N::X(E::A(1, 2), 3);
    let p = &raw mut n;
    unsafe {
        match &mut *p {
            N::X(E::A(x, y), z) => {
                let e = (p as *mut u8).add(4);
                *e = 1;
                *x += 10; *y += 20; *z += 30;
            }
            _ => return 0,
        }
        match &*p {
            N::X(E::B(w), z) => *w as u32 * 1000 + *z as u32,
            _ => 1,
        }
    }
}

pub fn case_nested_outer() -> u32 {
    let mut n = N::X(E::A(1, 2), 3);
    let p = &raw mut n;
    unsafe {
        match &mut *p {
            N::X(E::A(x, y), z) => {
                *(p as *mut u8) = 1;
                *x = 10; *y = 20; *z = 30;
            }
            _ => return 0,
        }
        match &*p {
            N::Y { a, .. } => a[0] as u32,
            _ => 1,
        }
    }
}

pub fn case_slice_in_variant() -> u32 {
    let mut n = N::Y { a: [1, 2, 3, 4], b: 9 };
    let p = &raw mut n;
    unsafe {
        match &mut *p {
            N::Y { a, b } => {
                let s = &mut a[1..3];
                *(p as *mut u8) = 0;
                s[0] = 7;
                s[1] = 8;
                *b = 5;
                s[0] as u32 + s[1] as u32 * 10 + s.len() as u32 * 100 + a[3] as u32 * 1000
            }
            _ => 0,
        }
    }
}

pub fn case_cells_by_bytes() -> u32 {
    let k = K::P(Cell::new(3), Cell::new(4));
    unsafe {
        match &k {
            K::P(c, d) => {
                *(&raw const k as *mut u8) = 1;
                c.set(c.get() + 1);
                d.set(d.get() + 1);
            }
            _ => return 0,
        }
    }
    match &k { K::Q(c) => c.get() as u32, _ => 1 }
}

pub fn case_cells_by_value() -> u32 {
    let mut k = K::P(Cell::new(3), Cell::new(4));
    let p = &raw mut k;
    unsafe {
        match &*p {
            K::P(c, d) => {
                *p = K::Q(Cell::new(0x0506));
                c.set(c.get() + 1);
                d.set(d.get() + 1);
            }
            _ => return 0,
        }
        match &*p { K::Q(c) => c.get() as u32, _ => 1 }
    }
}

pub fn case_cells_same_shape() -> u32 {
    let mut k = K::P(Cell::new(3), Cell::new(4));
    let p = &raw mut k;
    unsafe {
        match &*p {
            K::P(_, d) => {
                *p = K::R(8, Cell::new(9));
                d.set(d.get() + 1);
            }
            _ => return 0,
        }
        match &*p { K::R(a, c) => *a as u32 * 100 + c.get() as u32, _ => 1 }
    }
}

pub fn case_no_variant() -> u8 {
    let mut e = E::A(5, 6);
    let p = &raw mut e;
    unsafe {
        match &mut *p {
            E::A(x, y) => {
                *(p as *mut u8) = 77;
                let r = *x + *y;
                *x = 1;
                *(p as *mut u8) = 0;
                r + *x
            }
            _ => 100,
        }
    }
}

pub fn case_reference_as_number() -> usize {
    let mut e = E::A(5, 6);
    let p = &raw mut e;
    unsafe {
        match &mut *p {
            E::A(_, y) => {
                *(p as *mut u8) = 2;
                (y as *mut u8 as usize) - (p as usize)
            }
            _ => 100,
        }
    }
}

pub fn case_back_again() -> u8 {
    let mut e = E::A(5, 6);
    let p = &raw mut e;
    unsafe {
        match &mut *p {
            E::A(x, y) => {
                *(p as *mut u8) = 1;
                let z = &mut *y;
                *z += 1;
                *(p as *mut u8) = 0;
                *z += 1;
                *x += 1;
                *x * 10 + *y
            }
            _ => 100,
        }
    }
}

pub fn case_argument() -> u8 {
    let mut e = E::A(5, 6);
    let p = &raw mut e;
    unsafe {
        match &mut *p {
            E::A(x, y) => {
                *(p as *mut u8) = 1;
                let q = &raw mut *y;
                add(x, q) + *q
            }
            _ => 100,
        }
    }
}

pub fn case_other_shape() -> u8 {
    let mut e = E::A(5, 6);
    let p = &raw mut e;
    unsafe {
        match &mut *p {
            E::A(x, y) => { *(p as *mut u8) = 1; *x + *y }
            _ => 100,
        }
    }
}

pub fn case_shared_other_shape() -> u8 {
    let mut e = E::A(5, 6);
    let p = &raw mut e;
    unsafe {
        match &*p {
            E::A(x, _) => { let q = x as *const u8; *(p as *mut u8) = 1; *q }
            _ => 100,
        }
    }
}

pub fn case_write_after() -> u16 {
    let mut e = E::A(5, 6);
    let p = &raw mut e;
    unsafe {
        if let E::A(x, _) = &mut *p { *(p as *mut u8) = 1; *x = 9; }
        match *p { E::B(n) => n, _ => 0 }
    }
}
