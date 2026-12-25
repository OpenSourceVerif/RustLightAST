// 058. Pattern Matching / Construct / Let Destructuring: let (a, b) = t;, let P { x, y } = p;, let [a, b, c] = arr;
// part: array

pub fn case_array() -> i32 {
    let arr = [1, 2, 3];
    let [a, b, c] = arr;
    a * 100 + b * 10 + c
}
