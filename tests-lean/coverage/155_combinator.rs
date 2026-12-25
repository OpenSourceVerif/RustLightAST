// 155. Error Handling / Recoverable Error / Combinator: opt.map(f), r.and_then(g), r.map_err(h)

pub fn case_option() -> i32 {
    Some(3)
        .map(|x| x * 2)
        .and_then(|x| if x > 5 { Some(x + 1) } else { None })
        .unwrap_or(0)
}

pub fn case_result() -> i32 {
    let r: Result<i32, i32> = Err(3);
    match r.map(|x| x + 1).map_err(|e| e * 10) {
        Ok(x) => x,
        Err(e) => -e,
    }
}
