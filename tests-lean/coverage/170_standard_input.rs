// 170. Standard Library / I/O / Standard Input: std::io::stdin().read_line(&mut s)

pub fn case_empty_input() -> usize {
    let mut s = String::new();
    std::io::stdin().read_line(&mut s).unwrap()
}
