// 002. Types / Primitive / Bool: true, false

fn both(a: bool, b: bool) -> bool {
    a & b
}

pub fn case_values() -> bool {
    both(true, !false)
}

pub fn case_order() -> bool {
    false < true
}
