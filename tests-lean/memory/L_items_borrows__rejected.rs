// Items in blocks: the borrow checker

// expect: rejected E0509
pub fn case_move_out_of_a_type_with_drop() -> Box<i32> {
    struct A(Box<i32>);
    impl Drop for A {
        fn drop(&mut self) {}
    }
    let a = A(Box::new(1));
    a.0
}

// expect: rejected E0505
pub fn case_moved_while_borrowed() -> i32 {
    struct A(Box<i32>);
    impl A {
        fn get(&self) -> &i32 {
            &self.0
        }
    }
    let a = A(Box::new(1));
    let r = a.get();
    drop(a);
    *r
}

// expect: rejected E0507
pub fn case_error_in_the_function_of_a_block() -> i32 {
    struct A(Box<i32>);
    impl A {
        fn take(&self) -> Box<i32> {
            self.0
        }
    }
    *A(Box::new(1)).take()
}

// expect: rejected E0382
pub fn case_used_after_a_move() -> u32 {
    struct A(u32);
    let a = A(1);
    let b = a;
    a.0 + b.0
}
