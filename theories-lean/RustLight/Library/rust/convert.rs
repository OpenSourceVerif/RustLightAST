// The implementations of `From`: `T::from(x)` and `x.into()` call the one that fits both types.
// `identity` is the one for a value that has the type already.
pub fn identity<T>(x: T) -> T { x }
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Infallible {}

pub fn box_new<T>(t: T) -> Box<T> { Box::new(t) }
pub fn box_vec<T>(v: Vec<T>) -> Box<[T]> { v.into_boxed_slice() }
pub fn box_slice<T: Clone>(v: &[T]) -> Box<[T]> { v.to_vec().into_boxed_slice() }
pub fn box_slice_mut<T: Clone>(v: &mut [T]) -> Box<[T]> { v.to_vec().into_boxed_slice() }
pub fn box_array<T, const N: usize>(array: [T; N]) -> Box<[T]> { Box::new(array) }
pub fn box_string(s: String) -> Box<str> { s.into_boxed_str() }
pub fn box_str(s: &str) -> Box<str> { String::from(s).into_boxed_str() }

pub fn rc_new<T>(t: T) -> ::std::rc::Rc<T> { ::std::rc::Rc::new(t) }
pub fn rc_box<T: ?Sized>(v: Box<T>) -> ::std::rc::Rc<T> {
    unsafe {
        let p: *mut T = Box::into_raw(v);
        let layout: ::std::alloc::Layout = ::std::alloc::Layout::for_value(&*p);
        let rc: ::std::rc::Rc<T> = ::std::intrinsics::rc_from_place(p);
        if layout.size() != 0 { ::std::alloc::dealloc(p as *mut u8, layout); }
        rc
    }
}
pub fn rc_vec<T>(mut v: Vec<T>) -> ::std::rc::Rc<[T]> {
    unsafe {
        let rc: ::std::rc::Rc<[T]> = ::std::intrinsics::rc_from_place(v.as_slice());
        v.set_len(0);
        rc
    }
}
pub fn rc_slice<T: Clone>(v: &[T]) -> ::std::rc::Rc<[T]> { ::std::convert::rc_vec(v.to_vec()) }
pub fn rc_slice_mut<T: Clone>(v: &mut [T]) -> ::std::rc::Rc<[T]> { ::std::convert::rc_vec(v.to_vec()) }
pub fn rc_array<T, const N: usize>(v: [T; N]) -> ::std::rc::Rc<[T]> { ::std::rc::Rc::new(v) }
pub fn rc_string(v: String) -> ::std::rc::Rc<str> { ::std::convert::rc_str(v.as_str()) }
pub fn rc_str(v: &str) -> ::std::rc::Rc<str> { unsafe { ::std::intrinsics::rc_from_place(v) } }

pub fn vec_string(string: String) -> Vec<u8> { string.into_bytes() }
pub fn vec_str(s: &str) -> Vec<u8> { String::from(s).into_bytes() }

pub fn string_str(s: &str) -> String {
    let mut t: String = String::with_capacity(s.len());
    t.push_str(s);
    t
}
pub fn string_mut_str(s: &mut str) -> String { ::std::convert::string_str(s) }
pub fn string_string(s: &String) -> String { s.clone() }
pub fn string_char(c: char) -> String { let mut s: String = String::new(); s.push(c); s }
pub fn string_box(s: Box<str>) -> String { s.into_string() }

pub fn option_new<T>(val: T) -> Option<T> { Some(val) }
pub fn cell_new<T>(t: T) -> ::std::cell::Cell<T> { ::std::cell::Cell::new(t) }
pub fn unsafe_cell_new<T>(t: T) -> ::std::cell::UnsafeCell<T> { ::std::cell::UnsafeCell::new(t) }
pub fn ref_cell_new<T>(t: T) -> ::std::cell::RefCell<T> { ::std::cell::RefCell::new(t) }
pub fn once_cell_new<T>(value: T) -> ::std::cell::OnceCell<T> { ::std::cell::OnceCell::from_value(value) }
pub fn pin_box<T: ?Sized>(boxed: Box<T>) -> ::std::pin::Pin<Box<T>> { unsafe { ::std::pin::Pin::new_unchecked(boxed) } }

pub fn non_null_ref<T: ?Sized>(r: &T) -> ::std::ptr::NonNull<T> { ::std::ptr::NonNull::from_ref(r) }
pub fn non_null_mut<T: ?Sized>(r: &mut T) -> ::std::ptr::NonNull<T> { ::std::ptr::NonNull::from_mut(r) }
