pub unsafe fn assert_unchecked(cond: bool) { if !cond { unsafe { ::std::hint::unreachable_unchecked() } } }
pub fn black_box<T>(dummy: T) -> T { dummy }
