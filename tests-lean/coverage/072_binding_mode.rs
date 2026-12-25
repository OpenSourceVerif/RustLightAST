// 072. Pattern Matching / Match Feature / Binding Mode: match &opt { Some(v) => .. } (v: &T)

enum Opt {
    Some(Box<i32>),
    None,
}

fn read(o: &Opt) -> i32 {
    match o {
        Opt::Some(v) => **v,
        Opt::None => 0,
    }
}

fn bump(o: &mut Opt) {
    if let Opt::Some(v) = o {
        **v += 1;
    }
}

pub fn case_shared() -> i32 {
    let o = Opt::Some(Box::new(4));
    read(&o) * 10 + read(&o)
}

pub fn case_mutable() -> i32 {
    let mut o = Opt::Some(Box::new(4));
    bump(&mut o);
    bump(&mut o);
    read(&o)
}
