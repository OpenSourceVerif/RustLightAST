use rustlight_frontend::{parse, print};
use std::env;
use std::fs;
use std::io::{self, Write};
use std::process::ExitCode;

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args_os().skip(1);
    let path = args.next().ok_or("usage: rustlight-frontend FILE.rs")?;
    if args.next().is_some() {
        return Err("usage: rustlight-frontend FILE.rs".into());
    }

    let source = fs::read(&path)?;
    let (symbols, module) = parse(&source)
        .ok_or_else(|| format!("RustLight could not parse {}", path.to_string_lossy()))?;
    io::stdout().lock().write_all(&print(symbols, module))?;
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("{err}");
            ExitCode::FAILURE
        }
    }
}
