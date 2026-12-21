use isabelle_exported::{
    Bytes::List,
    RustLight::{Option as HOL, validate_closed},
};
use num_bigint::BigInt;
use std::{env, fs, path::Path};

fn list<A>(it: impl DoubleEndedIterator<Item = A>) -> List<A> {
    it.rfold(List::nil(), |tail, x| List::cons(x, tail))
}

fn bytes(data: &[u8]) -> List<BigInt> {
    list(data.iter().copied().map(BigInt::from))
}

// Match Rustlight_Import.inputs: lexical order within each directory,
// lib.rs as the root and a final mod.rs treated as the parent module.
type File = (List<List<BigInt>>, List<BigInt>);
fn collect(root: &Path, dir: &Path, files: &mut Vec<File>) {
    let mut paths: Vec<_> = fs::read_dir(dir)
        .unwrap()
        .map(|x| x.unwrap().path())
        .collect();
    paths.sort();
    for p in paths {
        if p.is_dir() {
            collect(root, &p, files);
        } else if p.extension().is_some_and(|e| e == "rs") {
            let path = p.strip_prefix(root).unwrap().with_extension("");
            let mut parts: Vec<_> = path.iter().map(|s| s.to_str().unwrap()).collect();
            if parts == ["lib"] {
                parts.clear();
            } else if parts.last() == Some(&"mod") {
                parts.pop();
            }
            files.push((
                list(parts.into_iter().map(|s| bytes(s.as_bytes()))),
                bytes(&fs::read(&p).unwrap()),
            ));
        }
    }
}

fn evaluate() {
    let args: Vec<_> = env::args().collect();
    let root = Path::new(&args[1]);
    let fuel = args[2].parse::<u32>().unwrap();
    let dir = root.file_name().unwrap().to_str().unwrap();
    let mut files = vec![];
    collect(root, root, &mut files);
    let names = fs::read_to_string(root.join("names")).unwrap();
    let result = validate_closed(
        BigInt::from(fuel),
        list(files.into_iter()),
        list(names.lines().map(|s| bytes(s.as_bytes()))),
    );
    match result {
        HOL::Some(mut rows) => {
            for name in names.lines() {
                let (tag, (v, c)) = rows.pop().expect("missing result");
                println!("{dir}\t{name}\t{tag}\t{v}\t{c}");
            }
            assert!(rows.pop().is_none());
        }
        HOL::None => {
            for name in names.lines() {
                println!("{dir}\t{name}\t19\t0\tfalse");
            }
        }
    }
}

fn main() {
    std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(evaluate)
        .unwrap()
        .join()
        .unwrap();
}
