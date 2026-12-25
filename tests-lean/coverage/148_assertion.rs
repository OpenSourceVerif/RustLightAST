// 148. Error Handling / Panic / Assertion: assert!(x > 0), assert_eq!(a, b), debug_assert!(c)

pub fn case_holds() -> i32 {
    let x = 3;
    assert!(x > 0);
    assert_eq!(x, 3);
    debug_assert!(x < 9);
    x
}

pub fn case_fails() -> i32 {
    let x = 3;
    assert!(x > 5, "small");
    x
}
