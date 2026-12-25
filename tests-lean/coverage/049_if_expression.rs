// 049. Statements & Control Flow / Conditional / If Expression: let y = if c { 1 } else { 2 };

pub fn case_value() -> i32 {
    let c = false;
    let y = if c { 1 } else { 2 };
    y
}

pub fn case_operand() -> i32 {
    let c = true;
    10 * (if c { 1 } else { 2 }) + if c { 3 } else { 4 }
}
