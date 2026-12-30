#[derive(Clone)]
enum FlagTree {
    Leaf(bool),
    Node(Box<FlagTree>, Box<FlagTree>),
}

#[derive(Clone)]
struct Pair {
    first: Box<u32>,
    second: Box<u32>,
}

#[derive(Clone, Copy)]
struct Counter(u32);

fn add(x: u8, y: u8) -> u8 { x + y }
fn subtract(x: i8, y: i8) -> i8 { x - y }
fn multiply(x: i16, y: i16) -> i16 { x * y }
fn divide(x: i32, y: i32) -> i32 { x / y }
fn remainder(x: i32, y: i32) -> i32 { x % y }
fn negate(x: i8) -> i8 { -x }
fn left(x: u8, y: i32) -> u8 { x << y }
fn right(x: i8, y: u32) -> i8 { x >> y }
fn fail_bool() -> bool { panic!("reached") }
fn all(tree: FlagTree) -> bool {
    match tree {
        FlagTree::Leaf(value) => value,
        FlagTree::Node(left, right) => all(*left) && all(*right),
    }
}
fn tree() -> FlagTree {
    FlagTree::Node(Box::new(FlagTree::Leaf(true)), Box::new(FlagTree::Leaf(false)))
}
fn fib(n: u32) -> u32 {
    if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
}

pub fn case_add() -> u8 { add(7, 15) }
pub fn case_add_limit() -> u8 { add(254, 1) }
pub fn case_add_overflow() -> u8 { add(255, 1) }
pub fn case_subtract() -> i8 { subtract(-3, 5) }
pub fn case_subtract_overflow() -> i8 { subtract(-128, 1) }
pub fn case_mul() -> i16 { multiply(-13, 7) }
pub fn case_mul_overflow() -> i16 { multiply(200, 200) }
pub fn case_div_sign() -> i32 { divide(-7, 3) }
pub fn case_div_zero() -> i32 { divide(17, 0) }
pub fn case_div_min() -> i32 { divide(-2147483648, -1) }
pub fn case_rem_sign() -> i32 { remainder(-7, 3) }
pub fn case_rem_zero() -> i32 { remainder(1, 0) }
pub fn case_rem_min() -> i32 { remainder(-2147483648, -1) }
pub fn case_neg() -> i8 { negate(47) }
pub fn case_neg_min() -> i8 { negate(-128) }
pub fn case_left() -> u8 { left(128, 1) }
pub fn case_left_width() -> u8 { left(1, 8) }
pub fn case_left_negative() -> u8 { left(1, -1) }
pub fn case_right() -> i8 { right(-64, 2) }
pub fn case_and_short() -> bool { false && fail_bool() }
pub fn case_or_short() -> bool { true || fail_bool() }
pub fn case_and_panic() -> bool { true && fail_bool() }
pub fn case_or_panic() -> bool { false || fail_bool() }
pub fn case_bitnot() -> u8 { !15u8 }
pub fn case_bitmix() -> u32 { (13u32 ^ 3u32) & 7u32 }
pub fn case_cast() -> i8 { 255u16 as i8 }
pub fn case_u128() -> u128 { 340282366920938463463374607431768211455u128 }
pub fn case_guard_first() -> u32 {
    match 7u32 { x if x > 4 => 1, 7 => 2, _ => 3 }
}
pub fn case_guard_next() -> u32 {
    match 2u32 { x if x > 4 => 1, 2 => 2, _ => 3 }
}
pub fn case_tree() -> bool { all(tree()) }
pub fn case_box_clone() -> bool {
    let a = tree();
    let b = a.clone();
    all(a) || all(b)
}
pub fn case_box_independent() -> u32 {
    let mut a = Box::new(3u32);
    let b = a.clone();
    *a = 11;
    *a + *b
}
pub fn case_move_box() -> u32 {
    let a = Box::new(23u32);
    let b = a;
    *b
}
pub fn case_partial_move() -> u32 {
    let pair = Pair { first: Box::new(5u32), second: Box::new(9u32) };
    let first = pair.first;
    *first + *pair.second
}
pub fn case_field_write() -> u32 {
    let mut pair = Pair { first: Box::new(2u32), second: Box::new(7u32) };
    pair.first = Box::new(6u32);
    *pair.first + *pair.second
}
pub fn case_copy_struct() -> u32 {
    let a = Counter(3);
    let b = a;
    a.0 + b.0
}
pub fn case_reference() -> u32 {
    let mut x = 10u32;
    let r = &mut x;
    *r = 8;
    x
}
pub fn case_tuple() -> u32 {
    let (x, y) = (5u32, 6u32);
    x + y
}
pub fn case_identity() -> u32 { std::convert::identity::<u32>(42) }
pub fn case_fib() -> u32 { fib(7) }
pub fn case_early_return() -> u32 {
    if true { return 3; }
    7
}
pub fn case_shadow() -> u32 {
    let x = 2u32;
    let y = { let x = x + 3; x };
    x + y
}
pub fn case_lazy_init() -> u32 {
    let x: u32;
    x = 12;
    x
}
pub fn case_rc() -> u32 {
    let p = std::rc::Rc::new(7u32);
    let q = p.clone();
    *p + *q
}

fn read_outer_name() -> u32 { 20 }
fn calls_top_level() -> u32 { read_outer_name() }

pub fn case_local_functions() -> u32 {
    let first = read_outer_name();
    fn read_outer_name() -> u32 { 2 }
    fn outer_helper() -> u32 { read_outer_name() }
    let inner = {
        fn read_outer_name() -> u32 { 3 }
        outer_helper() + read_outer_name()
    };
    first + inner + calls_top_level()
}

mod nested_scope {
    pub struct Measure;
    impl Measure {
        pub fn count(x: u32) -> u32 { x + 1 }
    }
    pub fn twice(x: u32) -> u32 {
        fn next(x: u32) -> u32 { Measure::count(x) }
        next(next(x))
    }
}

pub fn case_inline_module() -> u32 { nested_scope::twice(3) }
pub fn case_associated_call() -> u32 { nested_scope::Measure::count(4) }

enum Mixed { Empty, Named { count: u32 } }

fn count_mixed(v: Mixed) -> u32 {
    match v {
        Mixed::Empty => 0,
        Mixed::Named { count: n } => n,
    }
}

pub fn case_mixed_variant() -> u32 {
    count_mixed(Mixed::Empty) + count_mixed(Mixed::Named { count: 6 })
}

pub fn case_clone_shared_receiver() -> u32 {
    let x = 7u32;
    let r = &x;
    r.clone()
}

pub fn case_clone_mut_receiver() -> u32 {
    let mut x = 8u32;
    let r = &mut x;
    r.clone()
}

fn boxed_pair() -> Box<Pair> {
    Box::new(Pair { first: Box::new(3u32), second: Box::new(7u32) })
}

pub fn case_guard_boxed_struct() -> u32 {
    match *boxed_pair() {
        Pair { first: x, second: y } if *x > *y => 0,
        Pair { first: x, second: y } => *x * 10 + *y,
    }
}

pub fn case_guard_enum() -> bool {
    match tree() {
        FlagTree::Node(l, r) if all((*l).clone()) && all((*r).clone()) => false,
        FlagTree::Node(l, r) => all(*l) && !all(*r),
        FlagTree::Leaf(_) => false,
    }
}

pub fn case_nested_box_clone() -> u32 {
    let mut original = Box::new(Box::new(3u32));
    let copy = original.clone();
    **original = 8;
    **copy * 10 + **original
}

pub fn case_borrow_boxed_field() -> u32 {
    let mut pair = boxed_pair();
    pair.first = Box::new(4u32);
    let second = &mut *pair.second;
    *second = 9;
    *pair.first * 10 + *pair.second
}

pub fn case_rc_nested_clone() -> u32 {
    let a = std::rc::Rc::new(boxed_pair());
    let b = a.clone();
    *a.first * 10 + *b.second
}

pub fn case_sign_extend() -> i16 { (-1i8) as i16 }
pub fn case_sign_extend_unsigned() -> u16 { (-1i8) as u16 }
pub fn case_zero_extend_signed() -> i16 { 255u8 as i16 }

fn shift_signed(x: i8, n: i32) -> i8 { x >> n }
pub fn case_signed_right_round_down() -> i8 { shift_signed(-5, 1) }
pub fn case_signed_right_width() -> i8 { shift_signed(-5, 8) }
pub fn case_signed_right_negative() -> i8 { shift_signed(-5, -1) }

fn tick(x: &mut u32) -> u32 {
    *x = *x + 1;
    *x
}

fn digits(tens: u32, units: u32) -> u32 { tens * 10 + units }
pub fn case_argument_order() -> u32 {
    let mut x = 0u32;
    digits(tick(&mut x), tick(&mut x))
}

pub fn case_operand_order() -> u32 {
    let mut x = 0u32;
    tick(&mut x) * 10 + tick(&mut x)
}

pub fn case_nested_return() -> u32 {
    let value = match 3u32 {
        n if n > 1 => { if n == 3 { { return 41; } } 7u32 },
        _ => 9u32,
    };
    value + 1
}

// Monomorphic functions from integrated_tree/src/IntegratedTree_Test.rs.
mod integrated {
    #[derive(Clone)]
    pub enum FlagPair { Flags(bool, bool) }

    #[derive(Clone)]
    pub enum FlagTree {
        FTLeaf(FlagPair),
        FTNode(Box<FlagTree>, FlagPair, Box<FlagTree>),
    }

    pub fn flags_any(x0: FlagPair) -> bool {
        let FlagPair::Flags(x, y) = x0;
        x.clone() || y.clone()
    }

    pub fn ftree_any(x0: FlagTree) -> bool {
        match x0 {
            FlagTree::FTLeaf(p) => flags_any(p.clone()),
            FlagTree::FTNode(p0, p, p1) => {
                let l = *p0;
                let r = *p1;
                ftree_any(l.clone()) || (flags_any(p.clone()) || ftree_any(r.clone()))
            },
            _ => panic!("non-exhaustive match"),
        }
    }

    pub fn ftree_select(b: bool, l: FlagTree, r: FlagTree) -> FlagTree {
        if b.clone() { l.clone() } else { r.clone() }
    }

    pub fn ftree_select_owned(b: bool, l: FlagTree, r: FlagTree) -> FlagTree {
        if b { l } else { r }
    }

    fn flags_any_ref(p: &FlagPair) -> bool {
        let FlagPair::Flags(x, y) = *p;
        x || y
    }

    pub fn ftree_any_owned(t: FlagTree) -> bool {
        match t {
            FlagTree::FTLeaf(p) => flags_any_ref(&p),
            FlagTree::FTNode(l, p, r) =>
                ftree_any_owned(*l) || (flags_any_ref(&p) || ftree_any_owned(*r)),
        }
    }

    pub fn leaf(bit: bool) -> FlagTree {
        FlagTree::FTLeaf(FlagPair::Flags(false, bit))
    }

    pub fn sample(bit: bool) -> FlagTree {
        FlagTree::FTNode(Box::new(leaf(false)), FlagPair::Flags(false, false), Box::new(leaf(bit)))
    }
}

pub fn case_fixture_cloned() -> bool {
    integrated::ftree_any(integrated::ftree_select(false, integrated::leaf(false), integrated::sample(true)))
}

pub fn case_fixture_borrowed() -> bool {
    let t = integrated::ftree_select_owned(false, integrated::leaf(false), integrated::sample(true));
    integrated::ftree_any_owned(t) && !integrated::ftree_any_owned(integrated::sample(false))
}

enum Shape { Ready, Empty(), Value(u8) }
use crate::Shape::Empty;
use crate::Shape::Ready;

fn shape_value(x: Shape) -> u8 {
    match x {
        Ready => 10,
        Empty() => 20,
        Shape::Value(v) => v,
    }
}

pub fn case_unit_pattern() -> u8 { shape_value(Shape::Ready) }
pub fn case_empty_tuple_pattern() -> u8 { shape_value(Shape::Empty()) }
pub fn case_payload_pattern() -> u8 { shape_value(Shape::Value(37)) }
