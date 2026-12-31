// `resize` reserves once for all new elements.
pub fn case_resize_with() -> u64 {
    let mut v: Vec<u16> = Vec::with_capacity(1);
    v.push(7);
    v.resize_with(6, || 3);
    v.capacity() as u64
}

pub fn case_resize() -> u64 {
    let mut v: Vec<u16> = Vec::with_capacity(1);
    v.push(7);
    v.resize(6, 3);
    v.capacity() as u64
}
