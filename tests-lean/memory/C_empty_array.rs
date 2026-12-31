// Values without bytes are read and written nowhere, so also at the address 0.
fn id(x: usize) -> usize { x }

#[derive(Clone, Copy)] pub struct Unit;

pub fn case_write() -> u32 {
    let z: usize = id(0);
    unsafe { *(z as *mut ()) = (); 1 }
}

pub fn case_read() -> u32 {
    let z: usize = id(0);
    unsafe { let _y: () = *(z as *mut ()); 1 }
}

pub fn case_struct() -> u32 {
    let z: usize = id(0);
    unsafe { *(z as *mut Unit) = Unit; let _y: Unit = *(z as *mut Unit); 1 }
}

pub fn case_write_empty_array_misaligned() -> u32 {
    let z: usize = id(3);
    unsafe { *(z as *mut [u32; 0]) = []; 1 }
}
