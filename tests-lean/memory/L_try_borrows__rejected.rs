// L. `?` takes its operand by value

// expect: rejected E0382
pub fn case_used_again() -> i32 {
    fn f(r: Result<i32, String>) -> Result<i32, String> {
        let _a = r?;
        r
    }
    f(Ok(1)).unwrap()
}

// expect: rejected E0507
pub fn case_behind_a_reference() -> usize {
    fn f(r: &Option<String>) -> Option<usize> {
        Some((*r)?.len())
    }
    f(&None).unwrap_or(1)
}
