// 059. Pattern Matching / Construct / Let Else: let Some(v) = opt else { return; };

fn f(o: Option<i32>) -> i32 {
    let Some(v) = o else {
        return -1;
    };
    v * 2
}

pub fn case_both() -> i32 {
    f(Some(4)) * 10 + f(None)
}
