use std::rc::Rc;

fn scope_make() -> u32 { 7u32 }
fn scope_rc() -> Rc<u32> { let x = Rc::new(4u32); x.clone() }
fn scope_box() -> Box<u32> {
    let x = (Box::new(1u32), Box::new(2u32));
    x.0
}
fn scope_early() -> u32 {
    let _x = Box::new(4u32);
    { let y = Box::new(7u32); return *y; }
}
pub fn case_scope_extended() -> u32 { let r = &scope_make(); *r }
pub fn case_scope_mixed() -> u32 {
    let v = (&scope_make(), *Box::new(2u32));
    *v.0 + v.1
}
pub fn case_scope_box_borrow() -> u32 { let r = &*Box::new(17u32); *r }
pub fn case_scope_partial() -> u32 { *scope_box() }
pub fn case_scope_clone_return() -> u32 { *scope_rc() }
pub fn case_scope_nested_rc() -> u32 {
    let x = Rc::new(8u32);
    { let y = x.clone(); let _z = y; }
    *x
}
pub fn case_scope_early() -> u32 { scope_early() }
pub fn case_scope_overwrite() -> u32 {
    let mut v = Box::new(12u32);
    let a = *v;
    v = Box::new(5u32);
    a + *v
}
pub fn case_scope_discard() -> u32 { Box::new(42u32); 11u32 }
pub fn case_scope_reinit() -> u32 {
    let mut x = Box::new(6u32);
    let y = x;
    x = Box::new(9u32);
    *x + *y
}
