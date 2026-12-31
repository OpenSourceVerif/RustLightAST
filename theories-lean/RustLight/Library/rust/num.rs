#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TryFromIntError(());

// The number as a pointer, so that zero is not a value.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NonZeroUsize { ptr: ::std::ptr::NonNull<u8> }

impl NonZeroUsize {
    pub fn new(n: usize) -> Option<NonZeroUsize> {
        if n == 0 { None } else { Some(unsafe { NonZeroUsize::new_unchecked(n) }) }
    }
    pub unsafe fn new_unchecked(n: usize) -> NonZeroUsize {
        unsafe { NonZeroUsize { ptr: ::std::ptr::NonNull::new_unchecked(::std::ptr::without_provenance_mut(n)) } }
    }
    pub fn get(self) -> usize { self.ptr.as_ptr().addr() }
}
impl PartialOrd for NonZeroUsize {
    fn partial_cmp(&self, other: &NonZeroUsize) -> Option<::std::cmp::Ordering> { self.get().partial_cmp(&other.get()) }
}
impl Ord for NonZeroUsize {
    fn cmp(&self, other: &NonZeroUsize) -> ::std::cmp::Ordering { self.get().cmp(&other.get()) }
}
