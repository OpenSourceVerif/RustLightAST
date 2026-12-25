// 044. Statements & Control Flow / Statement / Let: let x = 1;, let mut x: i32 = 0;, let x; (initialized later)
// expect: rejected E0381

pub fn case_never_initialized() -> i32 {
    let x: i32;
    let c = false;
    if c {
        x = 1;
    }
    x
}
