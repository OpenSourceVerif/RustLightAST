// 134. Traits / Standard Trait / Others: Default, Deref; Clone, Copy, Drop: Ownership & Drop; Fn, FnMut, FnOnce: Closures; Iterator: Standard Library; Send, Sync: Concurrency & Async

use std::ops::{Deref, DerefMut};
struct Wrap(i32);

impl Deref for Wrap {
    type Target = i32;
    fn deref(&self) -> &i32 {
        &self.0
    }
}

impl DerefMut for Wrap {
    fn deref_mut(&mut self) -> &mut i32 {
        &mut self.0
    }
}

impl Default for Wrap {
    fn default() -> Wrap {
        Wrap(8)
    }
}

pub fn case_deref() -> i32 {
    let mut w = Wrap(3);
    *w += 1;
    *w
}

pub fn case_default() -> i32 {
    let w: Wrap = Default::default();
    w.0 + i32::default()
}
