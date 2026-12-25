// 057. Pattern Matching / Construct / If Let / While Let: if let Some(v) = opt { }, while let Some(x) = stack.pop() { }

enum Opt {
    Some(i32),
    None,
}

fn get(o: Opt) -> i32 {
    if let Opt::Some(v) = o { v } else { -1 }
}

pub fn case_if_let() -> i32 {
    get(Opt::Some(4)) * 10 + get(Opt::None)
}

pub fn case_let_chain() -> i32 {
    if let Opt::Some(v) = Opt::Some(3)
        && v > 2
        && let Opt::None = Opt::None
    {
        v
    } else {
        0
    }
}
