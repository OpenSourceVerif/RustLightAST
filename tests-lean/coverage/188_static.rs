// 188. Module & Global / Global Item / Static: static GREETING: &str = "hi";, static TABLE: [i32; 3] = [1, 2, 3];

static GREETING: &str = "hi";
static TABLE: [i32; 3] = [1, 2, 3];

pub fn case_table() -> i32 {
    let r: &'static i32 = &TABLE[1];
    *r * 10 + TABLE[2]
}

pub fn case_string() -> usize {
    GREETING.len()
}
