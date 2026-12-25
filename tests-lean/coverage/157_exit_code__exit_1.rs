// 157. Error Handling / Program Exit / Exit Code: std::process::exit(1), fn main() -> Result<(), E>, exit code 101 after a panic
// expect: exit 1

fn main() -> Result<(), i32> {
    Err(5)
}
