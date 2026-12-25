// 068. Pattern Matching / Pattern Kind / Range: 1..=5, 'a'..='z'
// part: characters

pub fn case_char() -> i32 {
    match 'q' {
        'a'..='z' => 1,
        _ => 0,
    }
}
