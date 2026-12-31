use std::mem;
use std::ptr;

// A trait object by hand
struct VTable { drop: unsafe fn(*mut ()), size: usize, align: usize, area: unsafe fn(*const ()) -> u32 }

struct DynShape { data: *mut (), vtable: &'static VTable }

struct Square { side: u32 }

struct Rect { w: Box<u32>, h: u32 }

unsafe fn drop_as<T>(p: *mut ()) { unsafe { drop(Box::from_raw(p as *mut T)); } }
unsafe fn area_square(p: *const ()) -> u32 { let s: &Square = unsafe { &*(p as *const Square) }; s.side * s.side }
unsafe fn area_rect(p: *const ()) -> u32 { let r: &Rect = unsafe { &*(p as *const Rect) }; *r.w * r.h }

static SQUARE: VTable = VTable { drop: drop_as::<Square>, size: mem::size_of::<Square>(), align: mem::align_of::<Square>(), area: area_square };
static RECT: VTable = VTable { drop: drop_as::<Rect>, size: mem::size_of::<Rect>(), align: mem::align_of::<Rect>(), area: area_rect };

impl DynShape {
    fn area(&self) -> u32 { unsafe { (self.vtable.area)(self.data) } }
}

impl Drop for DynShape {
    fn drop(&mut self) { unsafe { (self.vtable.drop)(self.data); } }
}

pub fn case_vtable() -> u32 {
    let shapes: [DynShape; 2] = [
        DynShape { data: Box::into_raw(Box::new(Square { side: 3 })) as *mut (), vtable: &SQUARE },
        DynShape { data: Box::into_raw(Box::new(Rect { w: Box::new(2), h: 5 })) as *mut (), vtable: &RECT },
    ];
    let mut n: u32 = 0;
    for s in &shapes { n = n * 100 + s.area() + s.vtable.size as u32; }
    n
}

// Callbacks with a context pointer
extern "C" fn add_to(ctx: *mut std::ffi::c_void, x: i32) { unsafe { *(ctx as *mut i32) += x; } }

fn each(xs: &[i32], f: extern "C" fn(*mut std::ffi::c_void, i32), ctx: *mut std::ffi::c_void) {
    for x in xs { f(ctx, *x); }
}

pub fn case_callback() -> i32 {
    let mut sum: i32 = 0;
    each(&[1, 2, 3], add_to, &raw mut sum as *mut std::ffi::c_void);
    sum
}

pub fn case_callback_cast() -> i32 {
    let mut sum: i32 = 0;
    each(&[1, 2, 3], add_to, &mut sum as *mut i32 as *mut _);
    sum
}

// A function pointer through a number
fn twice(x: i32) -> i32 { x * 2 }

pub fn case_function_through_a_number() -> i32 {
    let f: fn(i32) -> i32 = twice;
    let p: *const () = f as *const ();
    let g: fn(i32) -> i32 = unsafe { mem::transmute::<*const (), fn(i32) -> i32>(p) };
    g(21)
}

pub fn case_option_function_is_a_pointer() -> bool {
    let f: Option<fn(i32) -> i32> = None;
    let p: *const () = unsafe { mem::transmute(f) };
    p.is_null() && mem::size_of::<Option<fn(i32) -> i32>>() == mem::size_of::<usize>()
}

// A slab
union Slot { next: usize, value: u32 }

struct Slab { slots: [Slot; 4], free: usize }

impl Slab {
    fn new() -> Slab { Slab { slots: [Slot { next: 1 }, Slot { next: 2 }, Slot { next: 3 }, Slot { next: 4 }], free: 0 } }
    fn add(&mut self, value: u32) -> usize { let i: usize = self.free; self.free = unsafe { self.slots[i].next }; self.slots[i] = Slot { value }; i }
    fn remove(&mut self, i: usize) -> u32 { let v: u32 = unsafe { self.slots[i].value }; self.slots[i].next = self.free; self.free = i; v }
}

pub fn case_slab() -> usize {
    let mut s: Slab = Slab::new();
    let a: usize = s.add(10);
    let b: usize = s.add(20);
    let x: u32 = s.remove(a);
    let c: usize = s.add(30);
    a * 1000 + b * 100 + c * 10 + x as usize
}

// Splitting a borrow by hand
fn two<T>(xs: &mut [T], i: usize, j: usize) -> (&mut T, &mut T) {
    assert!(i != j && i < xs.len() && j < xs.len());
    let p: *mut T = xs.as_mut_ptr();
    unsafe { (&mut *p.add(i), &mut *p.add(j)) }
}

pub fn case_two_elements() -> i32 {
    let mut a: [i32; 3] = [1, 2, 3];
    let (x, y) = two(&mut a, 0, 2);
    mem::swap(x, y);
    *x += 10;
    a[0] * 100 + a[2]
}


pub fn case_take_and_replace() -> i32 {
    fn replace_with<T, F: FnOnce(T) -> T>(x: &mut T, f: F) { unsafe { let old: T = ptr::read(x); ptr::write(x, f(old)); } }
    let mut b: Box<i32> = Box::new(4);
    replace_with(&mut b, |b| Box::new(*b + 1));
    *b
}
