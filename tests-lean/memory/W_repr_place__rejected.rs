// W. `repr` on a type that it is not for

#[repr(u8)]
struct IntegerStruct(i32);

// expect: rejected E0517
pub fn case_integer_of_struct() -> i32 {
    IntegerStruct(1).0
}

#[repr(packed)]
enum PackedEnum {
    A,
    B,
}

// expect: rejected E0517
pub fn case_packed_enum() -> i32 {
    PackedEnum::B as i32
}
