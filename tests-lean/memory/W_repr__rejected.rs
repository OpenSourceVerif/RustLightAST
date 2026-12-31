// W. `repr`: hints that do not go together, or not with the type

#[repr(C, transparent)]
struct TransparentC(i32);

// expect: rejected E0692
pub fn case_transparent_c() -> i32 {
    TransparentC(1).0
}

#[repr(packed, align(4))]
struct PackedAlign(i32);

// expect: rejected E0587
pub fn case_packed_and_align() -> i32 {
    PackedAlign(1).0
}

#[repr(packed(2), packed(4))]
struct PackedTwice(i32);

// expect: rejected E0634
pub fn case_packed_twice() -> i32 {
    PackedTwice(1).0
}

#[repr(u8)]
#[repr(u16)]
enum TwoIntegers {
    A,
    B,
}

// expect: rejected E0566
pub fn case_two_integers() -> i32 {
    TwoIntegers::B as i32
}

#[repr(align(3))]
struct NoPower(i32);

// expect: rejected E0589
pub fn case_align_no_power_of_two() -> i32 {
    NoPower(1).0
}

#[repr(align(16))]
struct Aligned(i32);

struct Around {
    aligned: Aligned,
}

#[repr(packed)]
struct PackedAround {
    around: Around,
}

// expect: rejected E0588
pub fn case_packed_contains_aligned() -> i32 {
    let p = PackedAround { around: Around { aligned: Aligned(1) } };
    p.around.aligned.0
}
