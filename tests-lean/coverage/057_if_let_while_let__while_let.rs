// 057. Pattern Matching / Construct / If Let / While Let: if let Some(v) = opt { }, while let Some(x) = stack.pop() { }
// part: while let

pub fn case_while_let() -> i32 {
    let mut stack = vec![1, 2, 3];
    let mut s = 0;
    while let Some(x) = stack.pop() {
        s = s * 10 + x;
    }
    s
}
