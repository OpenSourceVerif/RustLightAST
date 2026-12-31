pub fn catch_unwind<F: FnOnce() -> T, T>(f: F) -> Result<T, ()> {
    let mut v: ::std::mem::MaybeUninit<T> = ::std::mem::MaybeUninit::uninit();
    if ::std::intrinsics::catch_unwind(f, &mut v) { Ok(unsafe { v.assume_init() }) } else { Err(()) }
}

// What a panic can carry here.
pub trait Payload { fn text(&self) -> &str; }
impl Payload for String { fn text(&self) -> &str { self.as_str() } }
impl Payload for &'static str { fn text(&self) -> &str { *self } }
pub fn panic_any<M: Payload + 'static>(msg: M) -> ! { ::std::intrinsics::panic_str(msg.text()) }
