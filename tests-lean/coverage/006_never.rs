// 006. Types / Primitive / Never: !

fn stop() -> ! {
    panic!("stop")
}

fn forever() -> ! {
    loop {}
}

pub fn case_coerces(/* to any type */) -> u8 {
    let x: u8 = if true { 4 } else { stop() };
    x
}

pub fn case_branch() -> u8 {
    let c = false;
    if c { forever() } else { 5 }
}

pub fn case_panics() -> u8 {
    stop()
}
