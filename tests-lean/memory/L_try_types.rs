// The type of `e?` if nothing else tells it, where `e` is never a value.

fn statement(n: u8) -> Result<u64, u8> {
    if n > 3 {
        Err(n)?;
    }
    Ok(1)
}

fn none(n: u8) -> Option<u64> {
    if n > 3 {
        None?;
    }
    Some(1)
}

fn tail(n: u8) -> Result<(), u8> {
    if n > 3 {
        Err(n)?
    }
    Ok(())
}

fn bound(n: u8) -> Result<u64, u8> {
    if n > 3 {
        let x = Err(n)?;
        let y = x;
    }
    Ok(1)
}

fn call(n: u8) -> Option<u64> {
    let v = if n > 3 { None? } else { 5u8 };
    Some(v as u64)
}

fn parse(n: u8) -> Result<u64, String> {
    let v = match n {
        0 => Err("zero")?,
        1 => 7,
        _ => None.ok_or(String::from("many"))?,
    };
    Ok(v)
}

pub fn case_statement() -> u64 {
    statement(5).is_err() as u64 + statement(1).unwrap()
}

pub fn case_none() -> u64 {
    none(5).is_none() as u64 + none(1).unwrap()
}

pub fn case_tail() -> u64 {
    tail(5).is_err() as u64 + tail(1).is_ok() as u64 * 2
}

pub fn case_bound() -> u64 {
    bound(5).is_err() as u64 + bound(1).unwrap()
}

pub fn case_call() -> u64 {
    call(5).is_none() as u64 + call(1).unwrap()
}

pub fn case_parse() -> u64 {
    parse(0).unwrap_err().len() as u64 * 100 + parse(1).unwrap() * 10 + parse(2).unwrap_err().len() as u64
}
