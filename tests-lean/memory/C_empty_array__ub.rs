// References to an array without elements at the address 0.
fn id(x: usize) -> usize { x }

// expect: ub null
pub fn case_reference() -> u32 {
    let z: usize = id(0);
    unsafe { let _r: &() = &*(z as *const ()); 1 }
}
