// What the programs under `experiments/` do not cover. The core programs are in
// `RustLightTests/Extra.lean`, under the same names.
use std::rc::Rc;

enum List { Cons(u32, Box<List>), Nil }
enum Opt { Some(u32), None }

fn fail_u8() -> u8 { panic!("reached") }

// Patterns
pub fn case_or_guard_retry() -> u8 { match (1u8, 2u8) { (x, _) | (_, x) if x == 2 => x, _ => 0 } }
pub fn case_or_guard_first() -> u8 { match (2u8, 2u8) { (x, _) | (_, x) if x == 2 => x + 10, _ => 0 } }
pub fn case_or_nested() -> u8 { match (3u8, 5u8) { (1 | 3, y @ (4 | 5)) => y, _ => 0 } }
pub fn case_at_range() -> u8 { match 5u8 { n @ 1..=9 => n * 2, n => n } }
pub fn case_range_exclusive() -> u8 { match 5u8 { 0..5 => 1, 5.. => 2 } }
pub fn case_range_negative() -> u8 { match -3i8 { ..-3 => 1, -3..=0 => 2, _ => 3 } }
pub fn case_string_pattern() -> u8 { match "ab" { "a" => 1, "ab" => 2, _ => 3 } }
pub fn case_guard_statement() -> u32 {
    let b = Box::new(4u32);
    match 4u32 { n if { let c = b.clone(); *c == n } => *b + n, _ => 0 }
}
pub fn case_match_mut() -> u32 {
    let mut o = Opt::Some(3);
    match &mut o { Opt::Some(x) => *x += 4, Opt::None => {} }
    match o { Opt::Some(x) => x, Opt::None => 0 }
}

// Moves, borrows and drops
fn sum(l: &List) -> u32 { match l { List::Cons(x, rest) => *x + sum(rest), List::Nil => 0 } }
pub fn case_list() -> u32 {
    let mut l = List::Nil;
    let mut i = 0u32;
    while i < 50 { l = List::Cons(i, Box::new(l)); i += 1; }
    sum(&l)
}
pub fn case_list_consume() -> u32 {
    let mut l = List::Cons(5, Box::new(List::Cons(7, Box::new(List::Nil))));
    let mut total = 0u32;
    loop { match l { List::Cons(x, rest) => { total = total * 10 + x; l = *rest; } List::Nil => { break; } } }
    total
}
pub fn case_move_in_loop() -> u32 {
    let mut b = Box::new(1u32);
    let mut i = 0u32;
    while i < 4 { let c = b; b = Box::new(*c * 2); i += 1; }
    *b
}
pub fn case_nested_partial_move() -> u32 {
    let x = (Box::new(1u32), (Box::new(2u32), Box::new(3u32)));
    let y = x.1.0;
    *y * 100 + *x.0 * 10 + *x.1.1
}
pub fn case_self_assign() -> u32 { let mut b = Box::new(4u32); b = Box::new(*b + 1); *b }
pub fn case_array_of_boxes() -> u32 {
    let mut a = [Box::new(1u32), Box::new(2u32)];
    let i = 1usize;
    *a[i] += 5;
    a[0] = Box::new(9);
    *a[0] * 10 + *a[i]
}
pub fn case_swap() -> u32 {
    fn swap(a: &mut u32, b: &mut u32) { let t = *a; *a = *b; *b = t; }
    let mut x = 3u32;
    let mut y = 8u32;
    swap(&mut x, &mut y);
    x * 10 + y
}
pub fn case_reborrow() -> u32 {
    fn count(r: &mut u32, n: u32) { if n == 0 { return; } *r += n; count(&mut *r, n - 1); }
    let mut x = 0u32;
    count(&mut x, 4);
    x
}
pub fn case_return_reference() -> u8 {
    fn pick<'a>(x: &'a u8, _y: &'a u8) -> &'a u8 { x }
    let a = 6u8;
    let b = 7u8;
    *pick(&a, &b)
}
pub fn case_clone_tuple() -> u32 {
    let mut a = (Box::new(1u32), Rc::new(2u32));
    let b = a.clone();
    *a.0 = 9;
    *a.0 * 100 + *b.0 * 10 + *b.1
}
pub fn case_reference_moved_box() -> u32 { let b = Box::new(5u32); let r = &*b; let x = *r; let c = b; *c + x }

// Closures
pub fn case_closure_counter() -> u32 {
    let mut n = 0u32;
    let mut f = move || { n += 1; n };
    f();
    f() * 10 + n
}
pub fn case_closure_nested_capture() -> u32 {
    let k = Rc::new(3u32);
    let f = move |x: u32| x * *k;
    let g = move |x: u32| f(x) + 1;
    g(4) + g(5)
}
pub fn case_closure_as_argument() -> u32 {
    fn apply(f: Rc<dyn Fn(u32) -> u32>, x: u32) -> u32 { f(x) }
    let y = Box::new(10u32);
    apply(Rc::new(move |x: u32| *y - x), 4)
}

// Control flow and the order of evaluation
pub fn case_nested_loops() -> u32 {
    let mut n = 0u32;
    let mut i = 0u32;
    while i < 5 {
        i += 1;
        let mut j = 0u32;
        loop {
            j += 1;
            if j == 2 { continue; }
            if j > i { break; }
            n += j;
        }
    }
    n
}
pub fn case_break_in_match() -> u32 {
    let mut i = 0u32;
    loop { let b = Box::new(i); match *b { 3 => { break; } _ => { i += 1; } } }
    i
}
pub fn case_assign_value_first() -> u8 { let mut a = [0u8, 0u8]; let i = 5usize; a[i] = fail_u8(); a[0] }
pub fn case_assign_out_of_bounds() -> u8 { let mut a = [0u8, 1u8]; let i = 5usize; a[i] = 3; a[0] }
pub fn case_panic_nested() -> u32 {
    fn down(n: u32) -> u32 { let b = Box::new(n); if n == 0 { 1 / n } else { down(n - 1) + *b } }
    down(3)
}
pub fn case_bool_order() -> bool { (false < true) & !(true <= false) ^ (true == false) }
pub fn case_bool_cast() -> u32 { true as u32 + false as u32 }
pub fn case_i128() -> i128 { let x = i128::MIN; x + 1 }
