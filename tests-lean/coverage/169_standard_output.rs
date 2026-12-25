// 169. Standard Library / I/O / Standard Output: println!("{}", x), print!("{} ", x), eprintln!("{}", e)

pub fn case_print() -> i32 {
    let x = 5;
    print!("{} ", x);
    println!("{}", x + 1);
    eprintln!("{}", x);
    x
}
