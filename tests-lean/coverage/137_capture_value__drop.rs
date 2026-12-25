// 137. Closures / Capture / By Value: let f = move || x + 1;, let f = || drop(s);
// part: drop

pub fn case_drop() -> usize {
    let s = std::rc::Rc::new(1);
    let t = s.clone();
    let f = || drop(s);
    f();
    std::rc::Rc::strong_count(&t)
}
