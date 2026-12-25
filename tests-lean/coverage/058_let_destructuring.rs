// 058. Pattern Matching / Construct / Let Destructuring: let (a, b) = t;, let P { x, y } = p;, let [a, b, c] = arr;

struct P {
    x: i32,
    y: i32,
}

pub fn case_tuple() -> i32 {
    let t = (1, (2, 3));
    let (a, (b, c)) = t;
    a * 100 + b * 10 + c
}

pub fn case_struct() -> i32 {
    let p = P { x: 4, y: 5 };
    let P { y, x: z } = p;
    y * 10 + z
}
