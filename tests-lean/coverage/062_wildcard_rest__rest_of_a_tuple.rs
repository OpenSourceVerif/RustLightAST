// 062. Pattern Matching / Pattern Kind / Wildcard & Rest: _, (a, ..), P { x, .. }
// part: rest of a tuple

pub fn case_tuple_rest() -> i32 {
    let (a, .., d) = (1, 2, 3, 4);
    a * 10 + d
}
