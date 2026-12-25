// 094. Ownership & Drop / Drop / User-Defined Drop: impl Drop for Guard { fn drop(&mut self) { .. } }

struct Guard<'a>(&'a mut i32);

impl<'a> Drop for Guard<'a> {
    fn drop(&mut self) {
        *self.0 += 1;
    }
}

pub fn case_guard() -> i32 {
    let mut n = 0;
    {
        let _g = Guard(&mut n);
    }
    {
        let _g = Guard(&mut n);
    }
    n
}
