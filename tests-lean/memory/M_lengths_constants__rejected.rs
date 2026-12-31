// M. A constant that depends on itself

// expect: rejected E0391
pub fn case_constants() -> usize {
    const A: usize = B + 1;
    const B: usize = A;
    [0u8; A].len()
}
