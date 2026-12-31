// Programs rustc rejects. Each part starts with a line `//# name error`, and is
// compiled alone.

//# use_after_move E0382
fn main() { let a = Box::new(1u32); let b = a; let _ = *a + *b; }
//# move_twice E0382
fn main() { let a = Box::new(1u32); let _b = a; let _c = a; }
//# uninitialised E0381
fn main() { let a: u32; let _ = a + 1; }
//# whole_after_part E0382
fn main() { let a = (Box::new(1u32), Box::new(2u32)); let _b = a.0; let _c = a; }
//# borrow_after_part E0382
fn main() { let a = (Box::new(1u32), Box::new(2u32)); let _b = a.0; let _c = &a; }
//# move_in_loop E0382
fn main() { let a = Box::new(1u32); loop { let _b = a; } }
//# dangling_local E0597
fn main() { let r; { let x = 1u32; r = &x; } let _ = *r; }
//# dangling_continue E0597
fn main() {
    let mut r = &0u32;
    let mut i = 0u32;
    loop { if i == 1 { let _ = *r; break; } let x = 5u32; i += 1; r = &x; continue; }
}
//# dangling_box E0597
fn main() { let r; { let b = Box::new(1u32); r = &*b; } let _ = *r; }
//# dangling_overwritten E0506
fn main() { let mut b = Box::new(1u32); let r = &*b; b = Box::new(2u32); let _ = *r + *b; }
//# dangling_returned E0106
fn f() -> &u32 { let x = 1u32; &x }
fn main() { let _ = *f(); }
//# move_out_of_rc E0507
use std::rc::Rc;
fn main() { let a = Rc::new(Box::new(1u32)); let _b = *a; }
//# write_through_rc E0594
use std::rc::Rc;
fn main() { let mut a = Rc::new(1u32); *a = 2; }
//# borrow_mut_through_rc E0596
use std::rc::Rc;
fn main() { let mut a = Rc::new(1u32); let _r = &mut *a; }
//# once_twice E0382
fn main() { let b = Box::new(1u32); let f = move || b; let _x = f(); let _y = f(); }
//# mutable_closure_in_rc E0596
use std::rc::Rc;
fn main() { let mut n = 0u32; let f = Rc::new(move || { n += 1; n }); let _ = f(); }
//# clone_mutable_reference E0599
fn main() { let mut x = 1u32; let r = &mut x; let t = (r,); let _u = t.clone(); }
//# mixed_types E0308
fn main() { let _ = 1u8 + 2u16; }
//# condition_not_bool E0308
fn main() { if 1u8 { } }
//# negate_unsigned E0600
fn main() { let x = 1u8; let _ = -x; }
//# literal_range overflowing_literals
fn main() { let _ = 256u8; }
//# argument_count E0061
fn f(_x: u8) {}
fn main() { f(1, 2); }
//# match_not_exhaustive E0004
fn main() { match 3u8 { 0 => {}, 1 => {} } }
//# break_outside_loop E0268
fn main() { break; }
//# no_return_value E0308
fn f() -> u32 { }
fn main() { let _ = f(); }
//# only_in_tests E0425
#[cfg(test)]
fn f() {}
fn main() { f(); }
//# pattern_argument_type E0308
fn main() { let x: Option<u8> = None; match x { Some::<u16>(_) => {}, None => {} } }
//# pattern_argument_count E0107
fn main() { let x: Option<u8> = None; match x { Option::<u8, u8>::Some(_) => {}, None => {} } }
//# panic_with_borrowed E0597
fn main() { let s = String::from("a"); std::panic::panic_any(s.as_str()); }
