// 047. Statements & Control Flow / Statement / Item Declaration: fn helper() {} inside a function body
// part: other items

pub fn case_constant() -> i32 {
    const K: i32 = 3;
    struct P(i32);
    P(K).0
}
