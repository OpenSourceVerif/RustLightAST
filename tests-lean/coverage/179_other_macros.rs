// 179. Macros / Standard Macro / Other: dbg!(x), include_str!("a.txt"), env!("HOME"), concat!("a", "b")
// with: module support/179_data.rs

pub fn case_dbg() -> i32 {
    let x = 4;
    dbg!(x + 1)
}

pub fn case_compile_time() -> usize {
    concat!("a", "b", 1).len() * 10 + (env!("PATH").len() > 0) as usize + stringify!(a + b).len()
}

pub fn case_include() -> bool {
    include_str!("data.rs").len() > 3 && line!() > 0
}
