// 133. Traits / Standard Trait / Conversion: From, Into, TryFrom, AsRef

struct Km(i32);

impl From<i32> for Km {
    fn from(x: i32) -> Km {
        Km(x)
    }
}

fn length<S: AsRef<str>>(s: S) -> usize {
    s.as_ref().len()
}

pub fn case_from_into() -> i32 {
    let a = Km::from(3);
    let b: Km = 4.into();
    a.0 * 10 + b.0
}

pub fn case_try_from() -> bool {
    u8::try_from(300i32).is_err() && u8::try_from(200i32) == Ok(200)
}

pub fn case_as_ref() -> usize {
    length("ab") + length(String::from("abc"))
}
