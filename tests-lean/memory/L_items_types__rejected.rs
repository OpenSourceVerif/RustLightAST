// Items in blocks: errors of types and borrows in them

// expect: rejected E0308
pub fn case_two_types_with_one_name() {
    struct A(u8);
    let mut a = A(1);
    {
        struct A(u8);
        a = A(2);
    }
}

// expect: rejected E0133
pub fn case_unsafe_function() -> u8 {
    struct A(u8);
    impl A {
        unsafe fn get(&self) -> u8 {
            self.0
        }
    }
    A(1).get()
}

// expect: rejected E0040
pub fn case_drop_is_called() {
    struct A;
    impl Drop for A {
        fn drop(&mut self) {}
    }
    let mut a = A;
    a.drop();
}
