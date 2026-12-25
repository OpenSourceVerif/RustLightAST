// 055. Statements & Control Flow / Jump / Return: return x;, early return, tail expression fn f() -> i32 { 1 }
// part: as an expression

pub fn case_in_operand() -> i32 {
    let x = 3;
    let y = if x > 2 { return 8 } else { 1 };
    y + x
}
