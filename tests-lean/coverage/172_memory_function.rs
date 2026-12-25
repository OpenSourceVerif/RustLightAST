// 172. Standard Library / Utility / Memory Function: std::mem::swap(&mut a, &mut b), mem::replace, mem::take, mem::size_of::<T>()

pub fn case_swap() -> i32 {
    let mut a = Box::new(1);
    let mut b = Box::new(2);
    std::mem::swap(&mut a, &mut b);
    *a * 10 + *b
}

pub fn case_replace_take() -> i32 {
    let mut a = 4;
    let b = std::mem::replace(&mut a, 5);
    let c = std::mem::take(&mut a);
    b * 100 + c * 10 + a
}

pub fn case_size_of() -> usize {
    std::mem::size_of::<(u8, u32)>() * 10 + std::mem::size_of::<Option<Box<u8>>>()
}
