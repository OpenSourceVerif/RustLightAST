import RustLight.Frontend.Parser

/-!
# The standard library in Rust

Isabelle does not have this file. These items are in the tables of every crate,
under paths that begin with `::std`, where no item of a crate can be. A name of a
program means one of them only if the program has no item of that name. What the
functions need of the semantics is in `Elab/Library.lean`; the functions of
`::std::intrinsics` do not exist in Rust.
-/

namespace RustLight

def prelude_source : String := r#"
mod option {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Option<T> { None, Some(T) }

    impl<T> Option<T> {
        pub fn is_some(&self) -> bool { match self { Some(_) => true, None => false } }
        pub fn is_none(&self) -> bool { match self { Some(_) => false, None => true } }
        pub fn unwrap(self) -> T {
            match self { Some(x) => x, None => panic!("called `Option::unwrap()` on a `None` value") }
        }
        pub fn unwrap_or(self, default: T) -> T { match self { Some(x) => x, None => default } }
        pub fn as_ref(&self) -> Option<&T> { match self { Some(x) => Some(x), None => None } }
        pub fn as_mut(&mut self) -> Option<&mut T> { match self { Some(x) => Some(x), None => None } }
        pub fn take(&mut self) -> Option<T> { ::std::mem::replace(self, None) }
        pub fn replace(&mut self, value: T) -> Option<T> { ::std::mem::replace(self, Some(value)) }
        pub fn insert(&mut self, value: T) -> &mut T {
            *self = Some(value);
            match self { Some(x) => x, None => unreachable!() }
        }
        pub fn map<U, F: FnOnce(T) -> U>(self, f: F) -> Option<U> { match self { Some(x) => Some(f(x)), None => None } }
        pub fn and_then<U, F: FnOnce(T) -> Option<U>>(self, f: F) -> Option<U> { match self { Some(x) => f(x), None => None } }
        pub fn unwrap_or_else<F: FnOnce() -> T>(self, f: F) -> T { match self { Some(x) => x, None => f() } }
        pub fn ok_or<E>(self, e: E) -> Result<T, E> { match self { Some(x) => Ok(x), None => Err(e) } }
    }

    impl<T> Default for Option<T> { fn default() -> Option<T> { None } }
}

mod result {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Result<T, E> { Ok(T), Err(E) }

    impl<T, E> Result<T, E> {
        pub fn is_ok(&self) -> bool { match self { Ok(_) => true, Err(_) => false } }
        pub fn is_err(&self) -> bool { match self { Ok(_) => false, Err(_) => true } }
        pub fn ok(self) -> Option<T> { match self { Ok(x) => Some(x), Err(_) => None } }
        pub fn err(self) -> Option<E> { match self { Ok(_) => None, Err(e) => Some(e) } }
        pub fn unwrap(self) -> T {
            match self { Ok(x) => x, Err(_) => panic!("called `Result::unwrap()` on an `Err` value") }
        }
        pub fn unwrap_err(self) -> E {
            match self { Ok(_) => panic!("called `Result::unwrap_err()` on an `Ok` value"), Err(e) => e }
        }
        pub fn unwrap_or(self, default: T) -> T { match self { Ok(x) => x, Err(_) => default } }
        pub fn as_ref(&self) -> Result<&T, &E> { match self { Ok(x) => Ok(x), Err(e) => Err(e) } }
        pub fn as_mut(&mut self) -> Result<&mut T, &mut E> { match self { Ok(x) => Ok(x), Err(e) => Err(e) } }
        pub fn map_err<F, O: FnOnce(E) -> F>(self, op: O) -> Result<T, F> { match self { Ok(x) => Ok(x), Err(e) => Err(op(e)) } }
        pub fn and_then<U, F: FnOnce(T) -> Result<U, E>>(self, f: F) -> Result<U, E> {
            match self { Ok(x) => f(x), Err(e) => Err(e) }
        }
        pub fn map<U, F: FnOnce(T) -> U>(self, f: F) -> Result<U, E> { match self { Ok(x) => Ok(f(x)), Err(e) => Err(e) } }
    }
}

mod ops {
    pub trait Drop { fn drop(&mut self); }
    // Their functions are found by themselves, see `Env.register_impl`.
    pub trait Deref {}
    pub trait DerefMut {}
}

mod clone {
    pub trait Clone { fn clone(&self) -> Self; }
}

mod marker {
    pub trait Copy {}
    pub trait Send {}
    pub trait Sync {}
}

mod default {
    pub trait Default { fn default() -> Self; }

    impl Default for () { fn default() -> () { () } }
    impl Default for bool { fn default() -> bool { false } }
    impl Default for u8 { fn default() -> u8 { 0 } }
    impl Default for u16 { fn default() -> u16 { 0 } }
    impl Default for u32 { fn default() -> u32 { 0 } }
    impl Default for u64 { fn default() -> u64 { 0 } }
    impl Default for u128 { fn default() -> u128 { 0 } }
    impl Default for usize { fn default() -> usize { 0 } }
    impl Default for i8 { fn default() -> i8 { 0 } }
    impl Default for i16 { fn default() -> i16 { 0 } }
    impl Default for i32 { fn default() -> i32 { 0 } }
    impl Default for i64 { fn default() -> i64 { 0 } }
    impl Default for i128 { fn default() -> i128 { 0 } }
    impl Default for isize { fn default() -> isize { 0 } }
    impl<T: Default> Default for Box<T> { fn default() -> Box<T> { Box::new(<T as Default>::default()) } }
}

mod mem {
    pub fn take<T: Default>(dest: &mut T) -> T { ::std::mem::replace(dest, <T as Default>::default()) }
}

mod panic {
    pub fn catch_unwind<F: FnOnce() -> T, T>(f: F) -> Result<T, ()> {
        let mut v: ::std::mem::MaybeUninit<T> = ::std::mem::MaybeUninit::uninit();
        if ::std::intrinsics::catch_unwind(f, &mut v) { Ok(unsafe { v.assume_init() }) } else { Err(()) }
    }
}

mod cell {
    pub struct BorrowError;
    pub struct BorrowMutError;

    impl<T> RefCell<T> {
        pub fn try_borrow(&self) -> Result<Ref<T>, BorrowError> {
            if ::std::intrinsics::ref_cell_state(self) < 0 { Err(BorrowError) } else { Ok(self.borrow()) }
        }
        pub fn try_borrow_mut(&self) -> Result<RefMut<T>, BorrowMutError> {
            if ::std::intrinsics::ref_cell_state(self) != 0 { Err(BorrowMutError) } else { Ok(self.borrow_mut()) }
        }
        pub fn replace(&self, t: T) -> T { ::std::mem::replace(&mut *self.borrow_mut(), t) }
    }
    impl<T: Default> Cell<T> {
        pub fn take(&self) -> T { self.replace(<T as Default>::default()) }
    }
}

mod rc {
    impl<T> Rc<T> {
        pub fn get_mut(this: &mut Rc<T>) -> Option<&mut T> {
            if Rc::strong_count(this) == 1 && Rc::weak_count(this) == 0 {
                Some(unsafe { ::std::intrinsics::rc_get_mut(this) })
            } else {
                None
            }
        }
        pub fn try_unwrap(this: Rc<T>) -> Result<T, Rc<T>> {
            if Rc::strong_count(&this) == 1 { Ok(unsafe { ::std::intrinsics::rc_take(this) }) } else { Err(this) }
        }
        pub fn into_inner(this: Rc<T>) -> Option<T> { Rc::try_unwrap(this).ok() }
        pub unsafe fn increment_strong_count(ptr: *const T) {
            unsafe {
                let rc: Rc<T> = Rc::from_raw(ptr);
                ::std::mem::forget(Rc::clone(&rc));
                ::std::mem::forget(rc);
            }
        }
        pub unsafe fn decrement_strong_count(ptr: *const T) { unsafe { drop(Rc::from_raw(ptr)); } }
    }
    impl<T: Clone> Rc<T> {
        pub fn make_mut(this: &mut Rc<T>) -> &mut T {
            if Rc::strong_count(this) != 1 {
                let copy: Rc<T> = Rc::new((**this).clone());
                *this = copy;
            } else if Rc::weak_count(this) != 0 {
                unsafe {
                    let value: T = ::std::ptr::read(Rc::as_ptr(this));
                    ::std::mem::forget(::std::mem::replace(this, Rc::new(value)));
                }
            }
            unsafe { ::std::intrinsics::rc_get_mut(this) }
        }
    }
    impl<T> Weak<T> {
        pub fn upgrade(&self) -> Option<Rc<T>> {
            if self.strong_count() == 0 { None } else { Some(unsafe { ::std::intrinsics::weak_upgrade(self) }) }
        }
    }
}

mod ptr {
    impl<T> NonNull<T> {
        pub fn new(ptr: *mut T) -> Option<NonNull<T>> {
            if ptr.is_null() { None } else { Some(unsafe { NonNull::new_unchecked(ptr) }) }
        }
    }
}

mod const_ptr {
    impl<T> *const T {
        pub unsafe fn as_ref<'a>(self) -> Option<&'a T> {
            if self.is_null() { None } else { Some(unsafe { &*self }) }
        }
    }
}

mod mut_ptr {
    impl<T> *mut T {
        pub unsafe fn as_ref<'a>(self) -> Option<&'a T> {
            if self.is_null() { None } else { Some(unsafe { &*self }) }
        }
        pub unsafe fn as_mut<'a>(self) -> Option<&'a mut T> {
            if self.is_null() { None } else { Some(unsafe { &mut *self }) }
        }
    }
}

mod str {
    impl str {
        pub fn len(&self) -> usize { self.as_bytes().len() }
        pub fn is_empty(&self) -> bool { self.len() == 0 }
        pub fn as_bytes(&self) -> &[u8] { unsafe { ::std::mem::transmute::<&str, &[u8]>(self) } }
        pub fn to_string(&self) -> String { String::from(self) }
        pub fn to_owned(&self) -> String { String::from(self) }
    }
}

mod string {
    // The bytes in UTF-8.
    #[derive(Clone)]
    pub struct String { vec: Vec<u8> }

    impl String {
        pub fn new() -> String { String { vec: Vec::new() } }
        pub fn with_capacity(capacity: usize) -> String { String { vec: Vec::with_capacity(capacity) } }
        pub fn from(s: &str) -> String {
            let mut t: String = String::with_capacity(s.len());
            t.push_str(s);
            t
        }
        pub fn push_str(&mut self, string: &str) {
            for b in string.as_bytes() { self.vec.push(*b); }
        }
        pub fn push(&mut self, ch: char) {
            let c: u32 = ch as u32;
            if c < 0x80 { self.vec.push(c as u8); return; }
            if c < 0x800 { self.vec.push((0xc0 + c / 0x40) as u8); }
            else {
                if c < 0x10000 { self.vec.push((0xe0 + c / 0x1000) as u8); }
                else {
                    self.vec.push((0xf0 + c / 0x40000) as u8);
                    self.vec.push((0x80 + c / 0x1000 % 0x40) as u8);
                }
                self.vec.push((0x80 + c / 0x40 % 0x40) as u8);
            }
            self.vec.push((0x80 + c % 0x40) as u8);
        }
        pub fn len(&self) -> usize { self.vec.len() }
        pub fn capacity(&self) -> usize { self.vec.capacity() }
        pub fn is_empty(&self) -> bool { self.vec.is_empty() }
        pub fn clear(&mut self) { self.vec.clear(); }
        pub fn as_str(&self) -> &str { unsafe { ::std::mem::transmute::<&[u8], &str>(self.vec.as_slice()) } }
        pub fn into_bytes(self) -> Vec<u8> { self.vec }
    }

    impl ::std::ops::Deref for String {
        type Target = str;
        fn deref(&self) -> &str { self.as_str() }
    }
    impl Default for String { fn default() -> String { String::new() } }
}

mod slice {
    // The pointer is to the first of `len` elements.
    pub struct Iter<'a, T> { ptr: *const T, len: usize, marker: ::std::marker::PhantomData<&'a T> }
    pub struct IterMut<'a, T> { ptr: *mut T, len: usize, marker: ::std::marker::PhantomData<&'a mut T> }

    impl<'a, T> Iter<'a, T> {
        pub fn next(&mut self) -> Option<&'a T> {
            if self.len == 0 { None } else {
                let p: *const T = self.ptr;
                self.len -= 1;
                unsafe {
                    self.ptr = p.add(1);
                    Some(&*p)
                }
            }
        }
    }
    impl<'a, T> IterMut<'a, T> {
        pub fn next(&mut self) -> Option<&'a mut T> {
            if self.len == 0 { None } else {
                let p: *mut T = self.ptr;
                self.len -= 1;
                unsafe {
                    self.ptr = p.add(1);
                    Some(&mut *p)
                }
            }
        }
    }

    impl<T> [T] {
        pub fn iter(&self) -> Iter<'_, T> {
            Iter { ptr: self.as_ptr(), len: self.len(), marker: ::std::marker::PhantomData }
        }
        pub fn iter_mut(&mut self) -> IterMut<'_, T> {
            let len: usize = self.len();
            IterMut { ptr: self.as_mut_ptr(), len, marker: ::std::marker::PhantomData }
        }
        pub fn first(&self) -> Option<&T> { self.get(0) }
        pub fn last(&self) -> Option<&T> {
            if self.is_empty() { None } else { Some(&self[self.len() - 1]) }
        }
        pub fn get(&self, index: usize) -> Option<&T> {
            if index < self.len() { Some(&self[index]) } else { None }
        }
        pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
            if index < self.len() { Some(&mut self[index]) } else { None }
        }
        pub unsafe fn get_unchecked(&self, index: usize) -> &T { unsafe { &*self.as_ptr().add(index) } }
        pub unsafe fn get_unchecked_mut(&mut self, index: usize) -> &mut T {
            unsafe { &mut *self.as_mut_ptr().add(index) }
        }
    }
}

mod vec {
    pub fn from_elem<T: Clone>(elem: T, n: usize) -> Vec<T> {
        let mut v: Vec<T> = Vec::with_capacity(n);
        let mut i: usize = 1;
        while i < n {
            v.push(elem.clone());
            i += 1;
        }
        if n > 0 { v.push(elem); }
        v
    }

    // The elements from `start` up to `end` are left; the vector itself has none.
    pub struct IntoIter<T> { vec: Vec<T>, start: usize, end: usize }

    impl<T> IntoIter<T> {
        pub fn next(&mut self) -> Option<T> {
            if self.start == self.end { None } else {
                let i: usize = self.start;
                self.start += 1;
                Some(unsafe { ::std::ptr::read(self.vec.as_ptr().add(i)) })
            }
        }
    }
    impl<T> Drop for IntoIter<T> {
        fn drop(&mut self) { while let Some(x) = self.next() { ::std::mem::drop(x); } }
    }

    impl<T> Vec<T> {
        pub fn into_iter(mut self) -> IntoIter<T> {
            let end: usize = self.len();
            unsafe { self.set_len(0); }
            IntoIter { vec: self, start: 0, end }
        }
        pub fn push(&mut self, value: T) {
            let len: usize = self.len();
            if len == self.capacity() { self.reserve(1); }
            unsafe {
                ::std::ptr::write(self.as_mut_ptr().add(len), value);
                self.set_len(len + 1);
            }
        }
        pub fn pop(&mut self) -> Option<T> {
            if self.is_empty() { None } else {
                unsafe {
                    self.set_len(self.len() - 1);
                    Some(::std::ptr::read(self.as_ptr().add(self.len())))
                }
            }
        }
        pub fn is_empty(&self) -> bool { self.len() == 0 }
        pub fn insert(&mut self, index: usize, element: T) {
            let len: usize = self.len();
            if index > len { panic!("insertion index should be <= len"); }
            if len == self.capacity() { self.reserve(1); }
            unsafe {
                let p: *mut T = self.as_mut_ptr().add(index);
                if index < len { ::std::ptr::copy(p, p.add(1), len - index); }
                ::std::ptr::write(p, element);
                self.set_len(len + 1);
            }
        }
        pub fn remove(&mut self, index: usize) -> T {
            let len: usize = self.len();
            if index >= len { panic!("removal index should be < len"); }
            unsafe {
                let p: *mut T = self.as_mut_ptr().add(index);
                let value: T = ::std::ptr::read(p);
                ::std::ptr::copy(p.add(1), p, len - index - 1);
                self.set_len(len - 1);
                value
            }
        }
        pub fn truncate(&mut self, len: usize) {
            let old: usize = self.len();
            if len < old {
                unsafe {
                    let p: *mut T = self.as_mut_ptr();
                    self.set_len(len);
                    let mut i: usize = len;
                    while i < old {
                        ::std::ptr::drop_in_place(p.add(i));
                        i += 1;
                    }
                }
            }
        }
        pub fn clear(&mut self) { self.truncate(0); }
        pub fn as_slice(&self) -> &[T] { self }
        pub fn as_mut_slice(&mut self) -> &mut [T] { self }
    }

    impl<T> Default for Vec<T> { fn default() -> Vec<T> { Vec::new() } }
}
"#

/-- The items of the library, with the table of symbols that has their names. -/
def prelude_items (tab : Symtab) : Symtab × List Item :=
  (parse_text tab (source_chars (bytes_of_string prelude_source))).getD (tab, [])

end RustLight
