// 171. Standard Library / I/O / File: std::fs::read_to_string("a.txt"), File::create("b.txt")

use std::io::Write;

pub fn case_write_and_read() -> usize {
    let path = std::env::temp_dir().join(format!("rustlight_{}.txt", std::process::id()));
    {
        let mut f = std::fs::File::create(&path).unwrap();
        f.write_all(b"hello").unwrap();
    }
    let n = std::fs::read_to_string(&path).unwrap().len();
    std::fs::remove_file(&path).unwrap();
    n
}
