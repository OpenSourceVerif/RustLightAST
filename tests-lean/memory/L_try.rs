// L. The operator `?`

use std::cell::Cell;

struct List {
    next: Option<Box<List>>,
    v: i32,
}

pub fn case_option() -> i32 {
    fn next(x: Option<i32>) -> Option<bool> {
        let y = x?;
        Some(y > 1)
    }
    next(Some(2)).unwrap() as i32 + next(None).is_none() as i32 * 10
}

pub fn case_chain() -> i32 {
    fn third(s: &List) -> Option<i32> {
        Some(s.next.as_ref()?.next.as_ref()?.v)
    }
    let last = List { next: None, v: 9 };
    let l = List { next: Some(Box::new(List { next: Some(Box::new(last)), v: 2 })), v: 1 };
    third(&l).unwrap() + third(l.next.as_ref().unwrap()).unwrap_or(l.v)
}

fn positive(x: i32) -> Result<i32, u8> {
    if x < 0 { Err(7) } else { Ok(x) }
}

pub fn case_result() -> i32 {
    fn sum(x: i32) -> Result<i32, u8> {
        Ok(positive(x)? + positive(x - 5)?)
    }
    sum(9).unwrap() + sum(3).unwrap_err() as i32
}

pub fn case_error_from() -> usize {
    fn number(x: i32) -> Result<i32, u32> {
        Ok(positive(x)?)
    }
    fn text(b: bool) -> Result<i32, String> {
        let r: Result<i32, &'static str> = if b { Ok(1) } else { Err("odd") };
        Ok(r? + 1)
    }
    fn boxed(x: i32) -> Result<i32, Box<u8>> {
        Ok(positive(x)?)
    }
    number(-1).unwrap_err() as usize + text(false).unwrap_err().len() + *boxed(-3).unwrap_err() as usize
}

struct Noted<'a>(&'a Cell<i32>, i32);

impl<'a> Drop for Noted<'a> {
    fn drop(&mut self) {
        self.0.set(self.0.get() * 10 + self.1);
    }
}

pub fn case_drops() -> i32 {
    fn make<'a>(k: &'a Cell<i32>, fails: bool) -> Result<Noted<'a>, Noted<'a>> {
        if fails { Err(Noted(k, 1)) } else { Ok(Noted(k, 2)) }
    }
    fn all<'a>(k: &'a Cell<i32>, fails: bool) -> Result<i32, Noted<'a>> {
        let _a = Noted(k, 3);
        let _b = make(k, false)?;
        make(k, fails)?;
        let _c = Noted(k, 4);
        Ok(1)
    }
    let k = Cell::new(0);
    let r = all(&k, true);
    k.set(k.get() * 10 + 9);
    drop(r);
    drop(all(&k, false));
    k.get()
}

pub fn case_places() -> i32 {
    fn last_two(v: &mut Vec<i32>) -> Option<i32> {
        *v.last_mut()? += 5;
        Some(v.pop()? * v.pop()?)
    }
    let mut v = vec![1, 2, 3];
    last_two(&mut v).unwrap() + last_two(&mut v).unwrap_or(100)
}

pub fn case_reference() -> usize {
    fn longer(m: &mut Option<String>) -> Option<&mut String> {
        let s = m.as_mut()?;
        s.push('a');
        Some(s)
    }
    let mut m = Some(String::from("bc"));
    longer(&mut m).unwrap().push('d');
    m.unwrap().len()
}

pub fn case_closure() -> i32 {
    let f = |x: Option<i32>| {
        let y = x?;
        Some(y + 1)
    };
    f(Some(1)).unwrap() + f(None).unwrap_or(7)
}

pub fn case_blocks() -> i32 {
    fn all(x: Option<i32>) -> Option<i32> {
        if x.is_none() { None } else { x }?;
        unsafe { x }?;
        let y = match x {
            Some(1) => x?,
            Some(n) => { if n > 3 { None } else { Some(n) } }?,
            None => return Some(100),
        };
        Some(-(y as i8) as i32)
    }
    all(Some(1)).unwrap() + all(Some(7)).unwrap_or(20)
}

pub fn case_nested() -> i32 {
    fn both(x: Option<Option<i32>>) -> Option<i32> {
        Some(x?? + 1)
    }
    both(Some(Some(3))).unwrap() + both(Some(None)).unwrap_or(1)
}
