// L. `?` where the types do not fit

// expect: rejected E0277
pub fn case_no_conversion() -> i32 {
    fn f(x: Result<i32, u32>) -> Result<i32, u8> {
        Ok(x?)
    }
    f(Ok(1)).unwrap()
}

// expect: rejected E0277
pub fn case_option_in_result() -> i32 {
    fn f(x: Option<i32>) -> Result<i32, u8> {
        Ok(x?)
    }
    f(Some(1)).unwrap()
}

// expect: rejected E0277
pub fn case_result_in_option() -> i32 {
    fn f(x: Result<i32, u8>) -> Option<i32> {
        Some(x?)
    }
    f(Ok(1)).unwrap()
}

// expect: rejected E0277
pub fn case_in_a_number() -> i32 {
    let x: Option<i32> = Some(1);
    x?
}

// expect: rejected E0277
pub fn case_on_a_number() -> i32 {
    fn f(x: i32) -> Option<i32> {
        Some(x?)
    }
    f(1).unwrap()
}

// expect: rejected E0308
pub fn case_other_type() -> i64 {
    fn f(x: Option<i32>) -> Option<i64> {
        let y: i64 = x?;
        Some(y)
    }
    f(Some(3)).unwrap()
}
