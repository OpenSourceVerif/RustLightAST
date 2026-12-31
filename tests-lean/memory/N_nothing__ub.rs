// Two pointers into different storages have no distance.
// expect: ub bounds
pub fn case_distance_of_two() -> isize {
    let x: u8 = 1;
    let y: u8 = 2;
    unsafe { (&raw const x).offset_from(&raw const y) }
}
