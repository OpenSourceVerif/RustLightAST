// L. Associated constants and undefined behavior
struct Of<T>(T);

struct Table {
    drop: unsafe fn(*mut ()),
}

unsafe fn drop_box<T>(p: *mut ()) {
    unsafe { drop(Box::from_raw(p as *mut T)) }
}

impl<T> Of<T> {
    const SIZE: usize = size_of::<T>();
    const TABLE: &'static Table = &Table { drop: drop_box::<T> };
}

unsafe fn set(p: *const usize) {
    unsafe { *(p as *mut usize) = 2 }
}

// expect: ub readonly
pub fn case_written() -> usize {
    unsafe { set(&Of::<u8>::SIZE) };
    Of::<u8>::SIZE
}

// expect: ub free
pub fn case_table_of_another_type() -> i32 {
    let p = Box::into_raw(Box::new(1u64)) as *mut ();
    unsafe { (Of::<u8>::TABLE.drop)(p) };
    0
}

// expect: ub dangling
pub fn case_dropped_twice() -> i32 {
    let p = Box::into_raw(Box::new(1u64)) as *mut ();
    unsafe { (Of::<u64>::TABLE.drop)(p) };
    unsafe { (Of::<u64>::TABLE.drop)(p) };
    0
}
