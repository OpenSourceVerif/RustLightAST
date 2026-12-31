pub fn catch_unwind<F: FnOnce() -> T, T>(f: F) -> Result<T, ()> {
    let mut v: ::std::mem::MaybeUninit<T> = ::std::mem::MaybeUninit::uninit();
    if ::std::intrinsics::catch_unwind(f, &mut v) { Ok(unsafe { v.assume_init() }) } else { Err(()) }
}
