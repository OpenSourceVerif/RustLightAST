// Items in blocks: a name of a block is not known outside of it, and the borrow checker
// looks into the functions of the block.

// expect: rejected E0425
pub fn case_struct_out_of_its_block() -> u32 {
    {
        struct A(u32);
    }
    A(1).0
}

// expect: rejected E0425
pub fn case_use_out_of_its_block() {
    let mut a = 1;
    let mut b = 2;
    {
        use std::mem::swap;
    }
    swap(&mut a, &mut b);
}

// expect: rejected E0425
pub fn case_item_of_another_function() -> u32 {
    fn other() {
        struct A(u32);
    }
    A(1).0
}

// expect: rejected E0428
pub fn case_declared_twice() {
    struct A;
    struct A;
}

// expect: rejected E0530
pub fn case_variable_with_the_name_of_a_static() -> u32 {
    static LEVEL: u32 = 1;
    let LEVEL = 3;
    LEVEL
}
