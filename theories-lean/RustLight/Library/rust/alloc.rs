#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LayoutError;

impl Layout {
    pub fn from_size_align(size: usize, align: usize) -> Result<Layout, LayoutError> {
        if !align.is_power_of_two() || align > 1 << 63 || size > (1 << 63) - align { Err(LayoutError) }
        else { Ok(unsafe { Layout::from_size_align_unchecked(size, align) }) }
    }
    pub fn array<T>(n: usize) -> Result<Layout, LayoutError> {
        let size: usize = ::std::mem::size_of::<T>();
        if size != 0 && n > ((1 << 63) - ::std::mem::align_of::<T>()) / size { Err(LayoutError) }
        else { Ok(::std::intrinsics::layout_of_array::<T>(n)) }
    }
    pub fn for_value<T: ?Sized>(t: &T) -> Layout {
        unsafe { Layout::from_size_align_unchecked(::std::mem::size_of_val(t), ::std::mem::align_of_val(t)) }
    }
    pub fn pad_to_align(&self) -> Layout {
        unsafe { Layout::from_size_align_unchecked(self.size().next_multiple_of(self.align()), self.align()) }
    }
    pub fn extend(&self, next: Layout) -> Result<(Layout, usize), LayoutError> {
        let align: usize = self.align().max(next.align());
        let offset: usize = self.size().next_multiple_of(next.align());
        match Layout::from_size_align(offset + next.size(), align) {
            Ok(layout) => Ok((layout, offset)),
            Err(e) => Err(e),
        }
    }
}

pub fn handle_alloc_error(layout: Layout) -> ! { panic!("memory allocation failed") }
