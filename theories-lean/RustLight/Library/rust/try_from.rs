// The implementations of `TryFrom`, as in `convert`: `T::try_from(x)` and `x.try_into()` call the one
// that fits.

pub fn slice<T: Copy, const N: usize>(slice: &[T]) -> Result<[T; N], ::std::array::TryFromSliceError> {
    match slice.as_array::<N>() { Some(array) => Ok(*array), None => Err(::std::array::TryFromSliceError(())) }
}
pub fn slice_mut<T: Copy, const N: usize>(slice: &mut [T]) -> Result<[T; N], ::std::array::TryFromSliceError> {
    match slice.as_array::<N>() { Some(array) => Ok(*array), None => Err(::std::array::TryFromSliceError(())) }
}
pub fn slice_ref<T, const N: usize>(slice: &[T]) -> Result<&[T; N], ::std::array::TryFromSliceError> {
    match slice.as_array::<N>() { Some(array) => Ok(array), None => Err(::std::array::TryFromSliceError(())) }
}
pub fn slice_ref_mut<T, const N: usize>(slice: &mut [T]) -> Result<&mut [T; N], ::std::array::TryFromSliceError> {
    match slice.as_mut_array::<N>() { Some(array) => Ok(array), None => Err(::std::array::TryFromSliceError(())) }
}
pub fn vec<T, const N: usize>(mut vec: Vec<T>) -> Result<[T; N], Vec<T>> {
    if vec.len() != N { return Err(vec); }
    unsafe {
        vec.set_len(0);
        Ok(::std::ptr::read(vec.as_ptr() as *const [T; N]))
    }
}
pub fn boxed_slice<T, const N: usize>(slice: Box<[T]>) -> Result<Box<[T; N]>, Box<[T]>> {
    if slice.len() != N { return Err(slice); }
    Ok(unsafe { Box::from_raw(Box::into_raw(slice) as *mut [T; N]) })
}
