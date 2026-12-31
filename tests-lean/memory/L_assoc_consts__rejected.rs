// L. Associated constants that rustc refuses
trait Id {
    const ID: i32;
}

struct Good;
impl Id for Good {
    const ID: i32 = 1;
}

struct Missing;
impl Id for Missing {}

// expect: rejected E0046
pub fn case_missing() -> i32 {
    Missing::ID
}

struct OtherType;
impl Id for OtherType {
    const ID: u32 = 1;
}

// expect: rejected E0326
pub fn case_other_type() -> i32 {
    OtherType::ID
}

struct TooMany;
impl Id for TooMany {
    const ID: i32 = 1;
    const MORE: i32 = 2;
}

// expect: rejected E0438
pub fn case_not_in_the_trait() -> i32 {
    TooMany::ID
}

struct Extra;
impl Id for Extra {
    const ID: i32 = 1;
    fn more() {}
}

// expect: rejected E0407
pub fn case_method_not_in_the_trait() -> i32 {
    Extra::ID
}

struct Wrong;
impl Wrong {
    const A: i32 = true;
}

// expect: rejected E0308
pub fn case_value_of_another_type() -> i32 {
    Wrong::A
}

struct Plain;

// expect: rejected E0599
pub fn case_unknown() -> i32 {
    Plain::ID
}

// expect: rejected E0277
pub fn case_no_implementation() -> i32 {
    <Plain as Id>::ID
}

// expect: rejected E0576
pub fn case_unknown_in_the_trait() -> i32 {
    <Good as Id>::NAME
}

fn without_bound<T>(_: T) -> i32 {
    T::ID
}

// expect: rejected E0599
pub fn case_without_a_bound() -> i32 {
    without_bound(Good)
}

// expect: rejected E0790
pub fn case_without_a_type() -> i32 {
    Id::ID
}

// expect: rejected E0618
pub fn case_called() -> i32 {
    Good::ID()
}
