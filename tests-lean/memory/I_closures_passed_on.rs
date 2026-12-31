// Closures that went through generic functions and containers, and closures in closures.
use std::mem::{self, ManuallyDrop};

fn twice<T: Copy>(x: T) -> usize { let y = x; mem::size_of_val(&x) + mem::size_of_val(&y) }
fn clone_of<T: Clone>(x: &T) -> T { x.clone() }
struct S<'a> { r: &'a mut u64 }
fn give<F>(f: F) -> F { f }
fn wrap<F: FnMut() -> u64>(f: F) -> Option<F> { Some(f) }

pub fn case_copy() -> u64 { let h: u64 = 1; twice(ManuallyDrop::new(move || h)) as u64 }

pub fn case_used_twice() -> u64 { let h: u64 = 1; let f = ManuallyDrop::new(move || h); let g = f; f() + g() }

pub fn case_clone() -> u64 { let h: u64 = 1; let f = ManuallyDrop::new(move || h); clone_of(&f)() }

pub fn case_drop() -> u64 { let h: u64 = 1; let f = ManuallyDrop::new(move || h); drop(f); 1 }

pub fn case_option_works() -> u64 { let h: u64 = 1; twice(Some(move || h)) as u64 }

pub fn case_given_borrowed() -> u64 { let mut x: u64 = 1; let f = || { x += 1; 3u64 }; let mut g = give(f); g(); let z = &mut x; *z }

pub fn case_given_shared_borrowed() -> u64 { let mut x: u64 = 1; let f = || x + 1; let g = give(f); let y = g(); x += 1; x + y }

pub fn case_wrapped_borrowed() -> u64 { let mut x: u64 = 1; let mut g = wrap(|| { x += 1; 3u64 }).unwrap(); g(); x += 1; x }

pub fn case_option_borrowed() -> u64 { let mut x: u64 = 1; let mut g = Some(|| { x += 1; 3u64 }).unwrap(); g(); x += 1; x }

pub fn case_moved_borrowed() -> u64 { let mut x: u64 = 1; let f = || { x += 1; 3u64 }; let mut g = f; g(); x += 1; x }

pub fn case_reference_borrowed() -> u64 { let mut x: u64 = 1; let r = give(&mut x); *r += 1; x += 1; x }

pub fn case_struct_borrowed() -> u64 { let mut x: u64 = 1; let r = give(S { r: &mut x }); *r.r += 1; x += 1; x }

pub fn case_write_raw() -> u64 {
    let p: *mut u64 = Box::into_raw(Box::new(3u64));
    let f = || { let g = || p as usize; unsafe { *p = 7; } g(); unsafe { *p } };
    let x = f(); unsafe { drop(Box::from_raw(p)); } x
}

pub fn case_borrow_raw() -> u64 {
    let p: *mut (u64, u8) = Box::into_raw(Box::new((3u64, 4)));
    let f = || { let g = || p as usize; let q = unsafe { &raw mut (*p).0 }; g(); unsafe { *q } };
    let x = f(); unsafe { drop(Box::from_raw(p)); } x
}

pub fn case_reference_works_raw() -> u64 {
    let p: *mut u64 = Box::into_raw(Box::new(3u64));
    let r = &p; let s = &*r; unsafe { **r = 4; } let x = unsafe { **s }; unsafe { drop(Box::from_raw(p)); } x
}

struct Noted<'a>(&'a mut u64);
impl Drop for Noted<'_> { fn drop(&mut self) { *self.0 += 10; } }

pub fn case_dropped_before() -> u64 {
    let mut x: u64 = 1;
    let n = Noted(&mut x);
    let g = give(move || *n.0 + 1);
    let y = g();
    drop(g);
    x += y;
    x
}
