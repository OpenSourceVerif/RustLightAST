// `Drain` and `IntoIter` drop what is left in its place, without reading it.
use std::mem::ManuallyDrop;

pub fn case_drain() -> u64 {
    unsafe {
        let mut v: Vec<u64> = Vec::with_capacity(3);
        v.push(1);
        v.set_len(3);
        drop(v.drain(1..));
        v.len() as u64
    }
}

pub fn case_into_iter() -> u64 {
    unsafe {
        let mut v: Vec<u64> = Vec::with_capacity(3);
        v.set_len(3);
        drop(v.into_iter());
        1
    }
}

pub fn case_invalid() -> u64 {
    unsafe {
        let mut v: Vec<u8> = vec![1, 7, 1];
        let mut w: ManuallyDrop<Vec<bool>> = ManuallyDrop::new(Vec::from_raw_parts(v.as_mut_ptr() as *mut bool, 3, 3));
        drop(w.drain(1..));
        w.len() as u64
    }
}

pub fn case_clear() -> u64 {
    unsafe {
        let mut v: Vec<u64> = Vec::with_capacity(3);
        v.set_len(3);
        v.clear();
        v.len() as u64
    }
}
