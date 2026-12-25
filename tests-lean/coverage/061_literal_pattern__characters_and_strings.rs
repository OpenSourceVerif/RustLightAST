// 061. Pattern Matching / Pattern Kind / Literal: 0, 'a', true, "str"
// part: characters and strings

pub fn case_char() -> i32 {
    match 'x' {
        'a' => 1,
        'x' => 2,
        _ => 3,
    }
}

pub fn case_string() -> i32 {
    match "two" {
        "one" => 1,
        "two" => 2,
        _ => 3,
    }
}
