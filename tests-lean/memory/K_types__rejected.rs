// K. programs with an error of names, types, mutability or `unsafe`

use std::cell::{Cell, RefCell};

// expect: rejected E0308
pub fn case_mismatched_let() -> i32 {
    let x: i32 = true;
    x
}

// expect: rejected E0308
pub fn case_mutable_from_shared() -> i32 {
    let x: i32 = 5;
    let r: &mut i32 = &x;
    *r
}

fn takes_2(x: i32) -> i32 {
    x
}

// expect: rejected E0308
pub fn case_wrong_argument() -> i32 {
    takes_2(5u8)
}

fn result_3() -> i32 {
    1u8
}

// expect: rejected E0308
pub fn case_wrong_result() -> i32 {
    result_3()
}

// expect: rejected E0308
pub fn case_branches() -> i32 {
    let x = 1;
    if x > 0 { x } else { false }
}

// expect: rejected E0308
pub fn case_box_as_reference() -> i32 {
    let b = Box::new(5);
    let r: &i32 = b;
    *r
}

// expect: rejected E0308
pub fn case_array_length() -> i32 {
    let a: [i32; 2] = [1, 2, 3];
    a[0]
}

// expect: rejected E0317
pub fn case_if_without_else() -> i32 {
    let x = 1;
    let y: i32 = if x > 0 { 5 };
    y
}

fn takes_8(x: i32, y: i32) -> i32 {
    x + y
}

// expect: rejected E0061
pub fn case_argument_count() -> i32 {
    takes_8(5)
}

// expect: rejected E0057
pub fn case_closure_argument_count() -> i32 {
    let f = |x: i32| x;
    f(1, 2)
}

// expect: rejected E0425
pub fn case_unknown_value() -> i32 {
    nothing
}

// expect: rejected E0425
pub fn case_unknown_function() -> i32 {
    nothing()
}

// expect: rejected E0599
pub fn case_unknown_method() -> i32 {
    let x: i32 = 5;
    x.nothing()
}

struct S13;

// expect: rejected E0599
pub fn case_unknown_associated() -> i32 {
    S13::nothing()
}

// expect: rejected E0433
pub fn case_undeclared_type() -> i32 {
    Nothing::new()
}

struct S15 {
    x: i32,
}

// expect: rejected E0609
pub fn case_unknown_field() -> i32 {
    S15 { x: 1 }.y
}

// expect: rejected E0610
pub fn case_field_of_integer() -> i32 {
    let x: i32 = 1;
    x.y
}

struct S17 {
    x: i32,
}

// expect: rejected E0609
pub fn case_field_through_pointer() -> i32 {
    let s = S17 { x: 1 };
    let p = &raw const s;
    unsafe { p.x }
}

struct S18;

impl S18 {
    fn get(&self) -> i32 {
        1
    }
}

// expect: rejected E0599
pub fn case_method_through_pointer() -> i32 {
    let s = S18;
    let p = &raw const s;
    unsafe { p.get() }
}

struct S19 {
    x: i32,
    y: i32,
}

// expect: rejected E0063
pub fn case_missing_field() -> i32 {
    S19 { x: 1 }.x
}

struct S20 {
    x: i32,
}

// expect: rejected E0560
pub fn case_no_such_field() -> i32 {
    S20 { x: 1, z: 2 }.x
}

// expect: rejected E0614
pub fn case_dereference_of_integer() -> i32 {
    let x: i32 = 1;
    *x
}

// expect: rejected E0608
pub fn case_index_of_integer() -> i32 {
    let x: i32 = 1;
    x[0]
}

// expect: rejected E0277
pub fn case_index_by_i32() -> i32 {
    let a = [1, 2, 3];
    let i: i32 = 0;
    a[i]
}

#[derive(Clone, Copy)]
struct S24;

// expect: rejected E0369
pub fn case_add_structs() -> i32 {
    let s = S24;
    s + s;
    1
}

fn twice_25<T: Copy>(x: T) -> T {
    x + x
}

// expect: rejected E0369
pub fn case_add_parameter() -> i32 {
    let _ = twice_25(1);
    1
}

// expect: rejected E0600
pub fn case_negate_unsigned() -> i32 {
    let x: u32 = 1;
    let _ = -x;
    1
}

// expect: rejected E0618
pub fn case_not_a_function() -> i32 {
    let x: i32 = 1;
    x()
}

trait Show28 {
    fn show(&self) -> i32;
}

struct S28;

impl Show28 for S28 {
    fn show(&self) -> i32 {
        1
    }
}

fn show_28<T>(x: T) -> i32 {
    x.show()
}

// expect: rejected E0599
pub fn case_method_without_bound() -> i32 {
    show_28(S28)
}

struct S29;

impl S29 {
    fn get(&self) -> i32 {
        1
    }
}

fn get_29<T>(x: T) -> i32 {
    x.get()
}

// expect: rejected E0599
pub fn case_own_method_of_parameter() -> i32 {
    get_29(S29)
}

trait Need30 {
    fn need(&self) -> i32;
}

fn need_30<T: Need30>(x: T) -> i32 {
    x.need()
}

// expect: rejected E0277
pub fn case_bound_not_satisfied() -> i32 {
    need_30(1u8)
}

// expect: rejected E0277
pub fn case_not_copy_in_repeat() -> i32 {
    let a = [Box::new(1); 3];
    *a[0]
}

// expect: rejected E0599
pub fn case_cell_of_not_copy() -> i32 {
    let c = Cell::new(Box::new(1));
    *c.get()
}

// expect: rejected E0282
pub fn case_unknown_type_later() -> i32 {
    let v = None;
    if v.is_none() { 1 } else { 2 }
}

fn id_34<T>(x: T) -> T {
    x
}

// expect: rejected E0107
pub fn case_type_argument_count() -> i32 {
    id_34::<i32, i32>(1)
}

// expect: rejected E0268
pub fn case_break_outside() -> i32 {
    break;
    1
}

// expect: rejected E0267
pub fn case_break_in_closure() -> i32 {
    loop {
        let f = || break;
        f();
    }
}

// expect: rejected E0571
pub fn case_break_value_in_while() -> i32 {
    while true {
        break 1;
    }
    1
}

// expect: rejected E0426
pub fn case_unknown_label() -> i32 {
    loop {
        break 'nothing 1;
    }
}

// expect: rejected E0069
pub fn case_return_without_value() -> i32 {
    if true {
        return;
    }
    1
}

// expect: rejected E0070
pub fn case_assign_to_value() -> i32 {
    1 = 2;
    1
}

// expect: rejected E0067
pub fn case_compound_to_value() -> i32 {
    1 += 2;
    1
}

// expect: rejected E0054
pub fn case_cast_to_bool() -> i32 {
    let x: i32 = 1;
    if x as bool { 1 } else { 2 }
}

struct S43;

// expect: rejected E0605
pub fn case_cast_of_struct() -> i32 {
    S43 as i32
}

// expect: rejected E0607
pub fn case_cast_to_wide_pointer() -> i32 {
    let x = 1i32;
    let p = &raw const x;
    let s = p as *const [i32];
    unsafe { (&*s)[0] }
}

// expect: rejected E0308
pub fn case_pointer_mismatch() -> i32 {
    let x = 1i32;
    let p: *const u8 = &x;
    unsafe { *p as i32 }
}

// expect: rejected E0745
pub fn case_address_of_temporary() -> i32 {
    let p = &raw const 5;
    unsafe { *p }
}

// expect: rejected E0596
pub fn case_borrow_through_guard() -> i32 {
    let c = RefCell::new(1);
    let g = c.borrow_mut();
    *g = 2;
    *g
}

// expect: rejected E0596
pub fn case_push_to_immutable() -> i32 {
    let v = Vec::new();
    v.push(1);
    v[0]
}

// expect: rejected E0596
pub fn case_assign_element_of_immutable() -> i32 {
    let v = vec![1];
    v[0] = 2;
    v[0]
}

struct S50 {
    x: i32,
}

impl S50 {
    fn set(&mut self, x: i32) {
        self.x = x;
    }
}

// expect: rejected E0596
pub fn case_method_of_immutable() -> i32 {
    let s = S50 { x: 1 };
    s.set(2);
    s.x
}

struct S51 {
    x: i32,
}

impl S51 {
    fn set(&self, x: i32) {
        self.x = x;
    }
}

// expect: rejected E0594
pub fn case_change_through_shared_self() -> i32 {
    let s = S51 { x: 1 };
    s.set(2);
    s.x
}

struct S52<'a> {
    r: &'a mut i32,
}

fn set_52(r: &mut i32) {
    *r = 2;
}

// expect: rejected E0596
pub fn case_implicit_reborrow_through_shared() -> i32 {
    let mut x = 1;
    let s = S52 { r: &mut x };
    let t = &s;
    set_52(t.r);
    *s.r
}

struct S53;

impl Drop for S53 {
    fn drop(&mut self) {}
}

// expect: rejected E0040
pub fn case_drop_by_name() -> i32 {
    let s = S53;
    Drop::drop(&mut { s });
    1
}

unsafe fn danger_54() -> i32 {
    1
}

// expect: rejected E0133
pub fn case_unsafe_function() -> i32 {
    danger_54()
}

struct S55;

impl S55 {
    unsafe fn danger(&self) -> i32 {
        1
    }
}

// expect: rejected E0133
pub fn case_unsafe_method() -> i32 {
    S55.danger()
}

struct S56;

trait Danger56 {
    unsafe fn danger(&self) -> i32;
}

impl Danger56 for S56 {
    unsafe fn danger(&self) -> i32 {
        1
    }
}

// expect: rejected E0133
pub fn case_unsafe_method_of_trait() -> i32 {
    S56.danger()
}

// expect: rejected E0133
pub fn case_address_of_field_through_pointer() -> i32 {
    let t = (1, 2);
    let p = &raw const t;
    let q = &raw const (*p).1;
    unsafe { *q }
}

// expect: rejected E0527
pub fn case_slice_pattern_length() -> i32 {
    let [a, b] = [1, 2, 3];
    a + b
}

struct S59(i32);

// expect: rejected E0023
pub fn case_pattern_field_count() -> i32 {
    let S59(a, b) = S59(1);
    a + b
}

struct S60 {
    x: i32,
    y: i32,
}

// expect: rejected E0027
pub fn case_pattern_missing_field() -> i32 {
    let S60 { x } = S60 { x: 1, y: 2 };
    x
}

struct S61 {
    x: i32,
}

// expect: rejected E0026
pub fn case_pattern_unknown_field() -> i32 {
    let S61 { x, z } = S61 { x: 1 };
    x + z
}

// expect: rejected E0408
pub fn case_alternatives() -> i32 {
    match (1, 2) {
        (x, 1) | (1, _) => 1,
        _ => 0,
    }
}

struct S63;

trait A63 {
    fn go(&self) -> i32;
}

trait B63 {
    fn go(&self) -> i32;
}

impl A63 for S63 {
    fn go(&self) -> i32 {
        1
    }
}

impl B63 for S63 {
    fn go(&self) -> i32 {
        2
    }
}

// expect: rejected E0034
pub fn case_two_methods() -> i32 {
    S63.go()
}
