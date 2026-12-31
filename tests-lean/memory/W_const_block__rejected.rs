// W. an element that is no constant has to be Copy

// expect: rejected E0277
pub fn case_call() -> usize {
    let a = [String::new(); 3];
    a.len()
}

// expect: rejected E0277
pub fn case_block() -> usize {
    let a = [{ Vec::<i32>::new() }; 3];
    a.len()
}
