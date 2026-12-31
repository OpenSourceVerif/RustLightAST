// `unsafe trait` and `unsafe impl`

// `zeroed` has to be the value whose bytes are all zero.
unsafe trait Zeroable: Copy {
    fn zeroed() -> Self;
}

unsafe impl Zeroable for u32 {
    fn zeroed() -> u32 {
        0
    }
}

struct Shared(*mut i32);

unsafe impl Send for Shared {}
unsafe impl std::marker::Sync for Shared {}

unsafe trait Raw {
    unsafe fn load(&self) -> i32;
    fn twice(&self) -> i32 {
        unsafe { self.load() * 2 }
    }
}

unsafe impl Raw for Shared {
    unsafe fn load(&self) -> i32 {
        unsafe { *self.0 }
    }
}

unsafe impl<T: Raw> Raw for Box<T> {
    unsafe fn load(&self) -> i32 {
        unsafe { (**self).load() + 1 }
    }
}

fn load_twice<T: Raw + Send>(x: &T) -> i32 {
    x.twice() + unsafe { x.load() }
}

pub fn case_zeroed() -> u32 {
    let n = <u32 as Zeroable>::zeroed();
    n + 1
}

pub fn case_methods() -> i32 {
    let mut n = 5;
    let s = Shared(&mut n);
    load_twice(&s) * 100 + unsafe { s.load() }
}

pub fn case_generic() -> i32 {
    let mut n = 5;
    let s = Box::new(Shared(&mut n));
    s.twice()
}
