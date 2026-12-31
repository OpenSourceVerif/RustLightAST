// M. size and alignment of enums: tags and niches

use std::cell::{Cell, RefCell};
use std::mem::{ManuallyDrop, MaybeUninit, align_of, size_of, size_of_val};
use std::ptr::NonNull;
use std::rc::{Rc, Weak};

enum Never {}

enum One {
    A,
}

enum Two {
    A,
    B,
}

enum Five {
    A,
    B,
    C,
    D,
    E,
}

enum OneWithFields {
    A(u32, u8),
}

enum Bytes {
    A(u8),
    B(u8),
    C,
}

enum OneLarge {
    Quit,
    Move { x: u8, y: u8 },
    Wide(u64),
}

enum Arrays {
    Short([u8; 2]),
    Long([u8; 9]),
}

enum Words {
    A([u32; 3]),
    B(u8),
    C(u16),
}

enum TagBetween {
    A(u8, u32),
    B(u32),
}

enum WithU128 {
    A(u128),
    B,
}

enum OnlyUnits {
    A(()),
    B([u64; 0]),
}

enum Shape {
    Point,
    Circle(u32),
    Square { side: u16 },
    Rectangle(u32, u32),
}

enum OwnerOrNot {
    A(Box<i32>),
    B,
    C,
}

enum OwnerOrNumber {
    A(Box<i32>),
    B(u8),
}

enum FlagAndMore {
    A(bool),
    B,
    C,
    D,
}

enum FlagAndNumber {
    A(bool, u32),
    B(u32),
    C,
}

enum CharOrByte {
    A(char),
    B(u8),
    C,
}

enum Message {
    Quit,
    Move { x: i32, y: i32 },
    Write(Vec<u8>),
    Color(u8, u8, u8),
}

enum List {
    Nil,
    Cons(i32, Box<List>),
}

enum Tree {
    Leaf(u8),
    Node(Box<Tree>, Box<Tree>),
}

enum Expr {
    Number(i64),
    Add(Box<Expr>, Box<Expr>),
    Negate(Box<Expr>),
}

enum Inner {
    A(u32),
    B,
    C,
}

enum Outer {
    X(Inner),
    Y,
    Z(u8),
}

enum Either<A, B> {
    Left(A),
    Right(B),
}

struct Flagged {
    n: u32,
    flag: bool,
}

struct Padded {
    n: u32,
    b: u8,
}

struct Named<'a> {
    name: &'a str,
    n: u8,
}

fn layout<T>() -> (usize, usize) {
    (size_of::<T>(), align_of::<T>())
}

// T, and one, two and three times Option around it
fn options<T>() -> [usize; 4] {
    [
        size_of::<T>(),
        size_of::<Option<T>>(),
        size_of::<Option<Option<T>>>(),
        size_of::<Option<Option<Option<T>>>>(),
    ]
}

pub fn case_without_variants() -> (usize, usize) {
    layout::<Never>()
}

// One variant needs no tag.
pub fn case_one_variant() -> [(usize, usize); 2] {
    [layout::<One>(), layout::<OneWithFields>()]
}

pub fn case_without_fields() -> [(usize, usize); 2] {
    [layout::<Two>(), layout::<Five>()]
}

pub fn case_byte_and_tag() -> (usize, usize) {
    layout::<Bytes>()
}

pub fn case_one_large_variant() -> [(usize, usize); 4] {
    [
        layout::<OneLarge>(),
        layout::<Arrays>(),
        layout::<Words>(),
        layout::<Shape>(),
    ]
}

// The tag goes where the variants leave room.
pub fn case_tag_beside_the_fields() -> (usize, usize) {
    layout::<TagBetween>()
}

pub fn case_with_u128() -> (usize, usize) {
    layout::<WithU128>()
}

pub fn case_variants_without_bytes() -> (usize, usize) {
    layout::<OnlyUnits>()
}

// A box has one value to spare, zero, which is not enough for two variants.
pub fn case_box_and_two_more() -> (usize, usize) {
    layout::<OwnerOrNot>()
}

pub fn case_box_or_number() -> (usize, usize) {
    layout::<OwnerOrNumber>()
}

// The tag is one of the values that a bool does not have.
pub fn case_bool_and_more() -> [(usize, usize); 2] {
    [layout::<FlagAndMore>(), layout::<FlagAndNumber>()]
}

pub fn case_char_and_more() -> (usize, usize) {
    layout::<CharOrByte>()
}

pub fn case_message() -> (usize, usize) {
    layout::<Message>()
}

pub fn case_recursive() -> [(usize, usize); 3] {
    [layout::<List>(), layout::<Tree>(), layout::<Expr>()]
}

pub fn case_enum_in_an_enum() -> [(usize, usize); 2] {
    [layout::<Inner>(), layout::<Outer>()]
}

pub fn case_arrays_of_enums() -> [(usize, usize); 3] {
    [
        layout::<[Two; 3]>(),
        layout::<[Option<u16>; 3]>(),
        layout::<[Shape; 2]>(),
    ]
}

pub fn case_option_of_integers() -> [(usize, usize); 6] {
    [
        layout::<Option<u8>>(),
        layout::<Option<i16>>(),
        layout::<Option<u32>>(),
        layout::<Option<i64>>(),
        layout::<Option<u128>>(),
        layout::<Option<usize>>(),
    ]
}

pub fn case_option_of_unit() -> [(usize, usize); 2] {
    [layout::<Option<()>>(), layout::<Option<[u32; 0]>>()]
}

// The options after the first one find room in the tag of the first.
pub fn case_options_of_integers() -> [[usize; 4]; 3] {
    [options::<u8>(), options::<u32>(), options::<u64>()]
}

pub fn case_options_of_bool() -> [usize; 4] {
    options::<bool>()
}

pub fn case_options_of_char() -> [usize; 4] {
    options::<char>()
}

pub fn case_options_of_unit() -> [usize; 4] {
    options::<()>()
}

pub fn case_options_of_enums() -> [[usize; 4]; 5] {
    [
        options::<One>(),
        options::<Two>(),
        options::<Five>(),
        options::<Bytes>(),
        options::<Shape>(),
    ]
}

pub fn case_option_of_never() -> [usize; 4] {
    options::<Never>()
}

// Zero is the only address that a reference does not have.
pub fn case_options_of_references() -> [[usize; 4]; 2] {
    [options::<&u8>(), options::<&mut [u32; 3]>()]
}

pub fn case_options_of_fat_references() -> [[usize; 4]; 3] {
    [
        options::<&[u8]>(),
        options::<&str>(),
        options::<&dyn Fn(i32) -> i32>(),
    ]
}

pub fn case_options_of_owners() -> [[usize; 4]; 4] {
    [
        options::<Box<i32>>(),
        options::<Rc<i32>>(),
        options::<Weak<i32>>(),
        options::<Box<[u8]>>(),
    ]
}

pub fn case_options_of_nonnull() -> [[usize; 4]; 2] {
    [options::<NonNull<u8>>(), options::<NonNull<[u8]>>()]
}

// A raw pointer has every value.
pub fn case_options_of_raw_pointers() -> [[usize; 4]; 2] {
    [options::<*const u8>(), options::<*mut [u8]>()]
}

// The capacity of a Vec has values to spare.
pub fn case_options_of_containers() -> [[usize; 4]; 2] {
    [options::<Vec<u8>>(), options::<String>()]
}

// What is in a cell may change, and is not used for a tag.
pub fn case_options_of_cells() -> [[usize; 4]; 3] {
    [
        options::<Cell<u8>>(),
        options::<Cell<bool>>(),
        options::<Cell<&i32>>(),
    ]
}

pub fn case_options_of_ref_cells() -> [[usize; 4]; 2] {
    [options::<RefCell<i32>>(), options::<RefCell<bool>>()]
}

pub fn case_options_of_maybe_uninit() -> [[usize; 4]; 3] {
    [
        options::<MaybeUninit<u8>>(),
        options::<MaybeUninit<bool>>(),
        options::<MaybeUninit<&i32>>(),
    ]
}

pub fn case_options_of_manually_drop() -> [[usize; 4]; 3] {
    [
        options::<ManuallyDrop<u32>>(),
        options::<ManuallyDrop<bool>>(),
        options::<ManuallyDrop<Box<i32>>>(),
    ]
}

pub fn case_options_of_tuples() -> [[usize; 4]; 4] {
    [
        options::<(u8, bool)>(),
        options::<(u32, u8)>(),
        options::<(u64, char)>(),
        options::<(&u8, u8)>(),
    ]
}

// Padding is not used for a tag.
pub fn case_options_of_structs() -> [[usize; 4]; 3] {
    [
        options::<Flagged>(),
        options::<Padded>(),
        options::<Named>(),
    ]
}

pub fn case_options_of_arrays() -> [[usize; 4]; 4] {
    [
        options::<[u8; 3]>(),
        options::<[bool; 2]>(),
        options::<[&u8; 2]>(),
        options::<[char; 0]>(),
    ]
}

pub fn case_results_with_unit() -> [(usize, usize); 4] {
    [
        layout::<Result<u32, ()>>(),
        layout::<Result<(), ()>>(),
        layout::<Result<(), Box<i32>>>(),
        layout::<Result<Vec<u8>, ()>>(),
    ]
}

pub fn case_results_of_integers() -> [(usize, usize); 4] {
    [
        layout::<Result<u8, u8>>(),
        layout::<Result<u8, u32>>(),
        layout::<Result<u64, u16>>(),
        layout::<Result<[u8; 5], u16>>(),
    ]
}

pub fn case_results_of_owners() -> [(usize, usize); 5] {
    [
        layout::<Result<Box<i32>, u8>>(),
        layout::<Result<Box<i32>, Box<i32>>>(),
        layout::<Result<&str, i32>>(),
        layout::<Result<Vec<u8>, String>>(),
        layout::<Result<Vec<u8>, i32>>(),
    ]
}

pub fn case_results_of_bool() -> [(usize, usize); 3] {
    [
        layout::<Result<bool, ()>>(),
        layout::<Result<bool, bool>>(),
        layout::<Result<(u32, bool), u32>>(),
    ]
}

pub fn case_results_with_never() -> [(usize, usize); 2] {
    [
        layout::<Result<u32, Never>>(),
        layout::<Result<Never, u8>>(),
    ]
}

pub fn case_generic_enum() -> [(usize, usize); 5] {
    [
        layout::<Either<u8, u64>>(),
        layout::<Either<(), ()>>(),
        layout::<Either<&u8, ()>>(),
        layout::<Either<Either<u8, u8>, u8>>(),
        layout::<Either<char, bool>>(),
    ]
}

pub fn case_struct_of_options() -> [(usize, usize); 3] {
    [
        layout::<(Option<u8>, Option<u8>)>(),
        layout::<(Option<u32>, u8)>(),
        layout::<(Option<Box<i32>>, Option<bool>, Option<char>)>(),
    ]
}

// Every variant takes the room of the largest.
pub fn case_size_of_values() -> [usize; 4] {
    let a: Shape = Shape::Point;
    let b: Shape = Shape::Rectangle(1, 2);
    let c: Option<u64> = None;
    let d: Option<&u8> = None;
    [
        size_of_val(&a),
        size_of_val(&b),
        size_of_val(&c),
        size_of_val(&d),
    ]
}
