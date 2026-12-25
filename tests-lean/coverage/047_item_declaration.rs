// 047. Statements & Control Flow / Statement / Item Declaration: fn helper() {} inside a function body

pub fn case_function() -> i32 {
    fn helper(x: i32) -> i32 {
        x + 1
    }
    helper(4)
}

pub fn case_used_before() -> i32 {
    let a = later();
    fn later() -> i32 {
        8
    }
    a
}
