// 052. Statements & Control Flow / Loop / For: for i in 0..n { }, for x in &v { }

pub fn case_range() -> i32 {
    let mut s = 0;
    for i in 0..5 {
        s = s * 2 + i;
    }
    s
}

pub fn case_array() -> i32 {
    let a = [1, 2, 3];
    let mut s = 0;
    for x in &a {
        s = s * 10 + *x;
    }
    s
}

pub fn case_vec() -> i32 {
    let mut s = 0;
    for x in vec![4, 5] {
        s += x;
    }
    s
}
