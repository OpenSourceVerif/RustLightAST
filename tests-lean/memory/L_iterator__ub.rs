// L. A written `impl Iterator` with raw pointers

struct Read {
    at: *const u32,
    left: usize,
}

impl Iterator for Read {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        unsafe {
            let x = *self.at;
            self.at = self.at.add(1);
            Some(x)
        }
    }
}

// expect: ub bounds
pub fn case_too_many() -> u32 {
    let a = [1, 2, 3];
    let mut n = 0;
    for x in (Read { at: a.as_ptr(), left: 4 }) {
        n += x;
    }
    n
}

// expect: ub dangling
pub fn case_after_free() -> u32 {
    let mut i = {
        let v = vec![1, 2];
        Read { at: v.as_ptr(), left: 2 }
    };
    i.next().unwrap()
}

// expect: ub alias
pub fn case_same_element_twice() -> u32 {
    struct Same(*mut u32);
    impl Iterator for Same {
        type Item = &'static mut u32;
        fn next(&mut self) -> Option<&'static mut u32> {
            unsafe { Some(&mut *self.0) }
        }
    }
    let mut x = 1;
    let mut i = Same(&mut x);
    let a = i.next().unwrap();
    let b = i.next().unwrap();
    *b = 2;
    *a = 3;
    *b
}
