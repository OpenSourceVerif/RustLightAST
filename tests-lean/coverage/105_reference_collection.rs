// 105. Borrowing & Lifetime / Reference in Data / Reference in Collection: Vec<&str>, [&i32; 3]

pub fn case_array() -> i32 {
    let x = 1;
    let y = 2;
    let a = [&x, &y, &x];
    *a[0] * 100 + *a[1] * 10 + *a[2]
}
