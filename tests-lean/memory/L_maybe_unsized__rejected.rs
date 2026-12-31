// L. Types without a size where one is needed

fn size<T>(t: &T) -> usize {
    std::mem::size_of_val(t)
}

// expect: rejected E0277
pub fn case_slice() -> usize {
    size(&[1, 2, 3][..])
}

// expect: rejected E0277
pub fn case_string() -> usize {
    size("abc")
}

// expect: rejected E0277
pub fn case_callable() -> usize {
    let b: Box<dyn FnMut()> = Box::new(|| ());
    size(&*b)
}

struct Pointer<T> {
    p: *const T,
}

// expect: rejected E0277
pub fn case_struct() -> usize {
    let p = Pointer { p: &[1, 2][..] as *const [i32] };
    1
}

impl<T> Pointer<T> {
    fn null() -> bool {
        true
    }
}

struct Holder<T: ?Sized> {
    p: *const T,
}

impl<T> Holder<T> {
    fn sized(&self) -> bool {
        self.p.is_null()
    }
}

// expect: rejected E0599
pub fn case_method_of_sized_types() -> bool {
    let h = Holder { p: "ab" as *const str };
    h.sized()
}
