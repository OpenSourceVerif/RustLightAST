// 005. Types / Primitive / Unit: ()

fn nothing() {}

fn pass(x: ()) -> () {
    x
}

pub fn case_unit() {
    let x = ();
    pass(x);
    nothing()
}

pub fn case_unit_in_tuple() -> u8 {
    let t = ((), 3u8);
    let () = t.0;
    t.1
}
