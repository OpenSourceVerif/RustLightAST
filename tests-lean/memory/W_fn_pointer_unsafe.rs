// `unsafe fn(..)`, functions with an ABI and with a fixed name, a table of functions behind
// pointers without a type.

unsafe fn read(p: *const i32) -> i32 {
    unsafe { *p }
}

fn zero(_: *const i32) -> i32 {
    0
}

extern "C" fn three(x: i32) -> i32 {
    x + 3
}

#[unsafe(no_mangle)]
pub extern "C" fn rustlight_test_four(x: i32) -> i32 {
    x + 4
}

unsafe extern "C" fn five(x: i32) -> i32 {
    x + 5
}

pub fn case_unsafe_pointer() -> i32 {
    let x = 6;
    let f: unsafe fn(*const i32) -> i32 = read;
    let g: unsafe fn(*const i32) -> i32 = zero;
    let h: unsafe fn(*const i32) -> i32 = |p| p.is_null() as i32;
    unsafe { f(&x) * 100 + g(&x) * 10 + h(std::ptr::null()) }
}

pub fn case_safe_to_unsafe() -> i32 {
    let f: fn(*const i32) -> i32 = zero;
    let g: unsafe fn(*const i32) -> i32 = f;
    let h = f as unsafe fn(*const i32) -> i32;
    unsafe { g(std::ptr::null()) + h(std::ptr::null()) }
}

pub fn case_unsafe_variable() -> i32 {
    let f = read;
    unsafe { f(&4) }
}

pub fn case_abi() -> i32 {
    let f: extern "C" fn(i32) -> i32 = three;
    let g: extern "C" fn(i32) -> i32 = rustlight_test_four;
    let h: unsafe extern "C" fn(i32) -> i32 = five;
    f(0) * 100 + g(0) * 10 + unsafe { h(0) }
}

struct Table {
    call: unsafe fn(*const (), i32) -> i32,
    drop: unsafe fn(*mut ()),
}

struct Object {
    data: *mut (),
    table: &'static Table,
}

static ADDER: Table = Table { call: call_adder, drop: drop_adder };

unsafe fn call_adder(data: *const (), x: i32) -> i32 {
    unsafe { *(data as *const i32) + x }
}

unsafe fn drop_adder(data: *mut ()) {
    unsafe { drop(Box::from_raw(data as *mut i32)) }
}

impl Object {
    fn adder(n: i32) -> Object {
        Object { data: Box::into_raw(Box::new(n)) as *mut (), table: &ADDER }
    }

    fn call(&self, x: i32) -> i32 {
        unsafe { (self.table.call)(self.data, x) }
    }
}

impl Drop for Object {
    fn drop(&mut self) {
        unsafe { (self.table.drop)(self.data) }
    }
}

pub fn case_table() -> i32 {
    let a = Object::adder(10);
    let b = Object::adder(20);
    a.call(1) * 100 + b.call(2)
}

struct Dropper<T> {
    run: unsafe fn(*mut T) -> i32,
}

unsafe fn take<T: Copy + Into32>(p: *mut T) -> i32 {
    unsafe { (*p).into32() }
}

trait Into32 {
    fn into32(self) -> i32;
}

impl Into32 for u8 {
    fn into32(self) -> i32 {
        self as i32
    }
}

pub fn case_generic_unsafe() -> i32 {
    let mut x = 200u8;
    let d = Dropper::<u8> { run: take::<u8> };
    unsafe { (d.run)(&mut x) }
}
