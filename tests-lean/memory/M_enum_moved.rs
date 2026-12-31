// A MaybeUninit is moved with all its bytes, also those that the variant in it does not have.
use std::mem::MaybeUninit;

#[repr(C, u8)]
#[derive(Clone, Copy)]
pub enum E { A(u8), B(u32), C }

#[repr(C)]
pub struct S { first: u8, e: MaybeUninit<E>, last: u16 }

fn byte<T>(p: *const T, i: usize) -> u8 { unsafe { *(p as *const u8).add(i) } }

fn pass(x: MaybeUninit<E>) -> MaybeUninit<E> { x }

pub fn case_zeroed() -> u8 {
    let x: MaybeUninit<E> = MaybeUninit::zeroed();
    byte(&raw const x, 7)
}

pub fn case_moved() -> u32 {
    let mut x: MaybeUninit<E> = MaybeUninit::new(E::A(1));
    unsafe { *(x.as_mut_ptr() as *mut u8).add(6) = 9; }
    let y: MaybeUninit<E> = x;
    let z: Box<MaybeUninit<E>> = Box::new(y);
    byte(&raw const *z, 6) as u32 * 100 + byte(&raw const *z, 4) as u32
}

pub fn case_matched_in_place() -> u32 {
    let mut x: MaybeUninit<E> = MaybeUninit::zeroed();
    let r: &mut E = unsafe { x.assume_init_mut() };
    let n: u32 = match r { E::A(n) => { *n += 3; *n as u32 } _ => 100 };
    let y: MaybeUninit<E> = x;
    let m: u32 = match unsafe { y.assume_init_ref() } { E::A(n) => *n as u32, _ => 100 };
    n * 10 + m + byte(&raw const y, 7) as u32
}

pub fn case_other_variant_after_move() -> u32 {
    let mut x: MaybeUninit<E> = MaybeUninit::new(E::B(0x01020304));
    unsafe { *(x.as_mut_ptr() as *mut u8) = 2; }
    let mut y: MaybeUninit<E> = x;
    unsafe { *(y.as_mut_ptr() as *mut u8) = 1; }
    match unsafe { y.assume_init() } { E::B(n) => n, _ => 0 }
}

pub fn case_in_struct() -> u32 {
    let mut s: S = S { first: 1, e: MaybeUninit::new(E::C), last: 2 };
    unsafe { (&raw mut s.e as *mut u32).add(1).write(77); *(&raw mut s.e as *mut u8) = 2; }
    let t: S = s;
    let mut a: [S; 1] = [t];
    unsafe { *(&raw mut a[0].e as *mut u8) = 1; }
    let [u] = a;
    let n: u32 = match unsafe { u.e.assume_init() } { E::B(n) => n, _ => 0 };
    n + u.first as u32 + u.last as u32
}

pub fn case_through_function() -> u8 {
    let x: MaybeUninit<E> = pass(MaybeUninit::zeroed());
    byte(&raw const x, 5) + byte(&raw const x, 6)
}

pub fn case_assigned() -> u32 {
    let mut a: [MaybeUninit<E>; 2] = [MaybeUninit::uninit(), MaybeUninit::zeroed()];
    a[0] = a[1];
    let first: u8 = byte(&raw const a, 7);
    a[1] = MaybeUninit::new(E::C);
    first as u32 + byte(&raw const a, 8) as u32
}

pub fn case_vec() -> u32 {
    let mut v: Vec<MaybeUninit<E>> = Vec::new();
    for _ in 0..5 { v.push(MaybeUninit::zeroed()); }
    let x: MaybeUninit<E> = v.swap_remove(1);
    let mut n: u32 = byte(&raw const x, 7) as u32;
    for i in 0..v.len() { n += byte(&raw const v[i], 7) as u32 + 1; }
    n
}

pub fn case_read_and_transmute() -> u32 {
    let x: MaybeUninit<Option<u32>> = MaybeUninit::zeroed();
    let y: MaybeUninit<Option<u32>> = unsafe { std::ptr::read(&raw const x) };
    let z: [u32; 2] = unsafe { std::mem::transmute(y) };
    z[0] + z[1]
}

pub fn case_pointer_kept() -> u32 {
    #[repr(C, u8)]
    enum P { A, B(*const u32) }
    let n: u32 = 5;
    let mut x: MaybeUninit<P> = MaybeUninit::new(P::B(&raw const n));
    unsafe { *(x.as_mut_ptr() as *mut u8) = 0; }
    let mut y: MaybeUninit<P> = x;
    let a: bool = matches!(unsafe { y.assume_init_ref() }, P::A);
    unsafe { *(y.as_mut_ptr() as *mut u8) = 1; }
    match unsafe { y.assume_init() } { P::B(p) => a as u32 * 10 + unsafe { *p }, P::A => 0 }
}

pub fn case_vec_and_box() -> u32 {
    let mut v: Vec<MaybeUninit<E>> = Vec::with_capacity(1);
    v.push(MaybeUninit::zeroed());
    v.push(MaybeUninit::zeroed());
    v.push(MaybeUninit::zeroed());
    let b: Box<[MaybeUninit<E>]> = v.into_boxed_slice();
    let mut n: u32 = byte(&raw const b[2], 7) as u32;
    let mut w: Vec<MaybeUninit<E>> = unsafe { Vec::from_raw_parts(Box::into_raw(b) as *mut MaybeUninit<E>, 3, 3) };
    n += byte(&raw const w[1], 6) as u32;
    w.insert(0, MaybeUninit::new(E::C));
    w.remove(1);
    n += byte(&raw const w[2], 6) as u32;
    let mut x: MaybeUninit<E> = MaybeUninit::new(E::C);
    std::mem::swap(&mut x, &mut w[1]);
    n += byte(&raw const x, 6) as u32;
    let y: MaybeUninit<E> = std::mem::replace(&mut x, MaybeUninit::uninit());
    n += byte(&raw const y, 6) as u32;
    n + w.len() as u32
}

pub fn case_captured() -> u8 {
    let x: MaybeUninit<E> = MaybeUninit::zeroed();
    let f = move || { let y: MaybeUninit<E> = x; byte(&raw const y, 6) };
    f()
}

pub fn case_static() -> u8 {
    static mut X: MaybeUninit<E> = MaybeUninit::zeroed();
    unsafe { let y: MaybeUninit<E> = X; byte(&raw const y, 6) + byte(&raw const X, 7) }
}

pub fn case_tuple_and_option() -> u8 {
    let t: (u8, MaybeUninit<E>) = (1, MaybeUninit::zeroed());
    let o: Option<(u8, MaybeUninit<E>)> = Some(t);
    match o { Some((n, x)) => n + byte(&raw const x, 6), None => 9 }
}

pub fn case_clone_and_rc() -> u8 {
    let a: std::rc::Rc<MaybeUninit<E>> = std::rc::Rc::new(MaybeUninit::zeroed());
    let x: MaybeUninit<E> = *a;
    let y: MaybeUninit<E> = x.clone();
    byte(&raw const y, 6) + byte(std::rc::Rc::as_ptr(&a), 7)
}
