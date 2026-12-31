#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Result<T, E> { Ok(T), Err(E) }

impl<T, E> Result<T, E> {
    pub fn is_ok(&self) -> bool { match self { Ok(_) => true, Err(_) => false } }
    pub fn is_err(&self) -> bool { match self { Ok(_) => false, Err(_) => true } }
    pub fn ok(self) -> Option<T> { match self { Ok(x) => Some(x), Err(_) => None } }
    pub fn err(self) -> Option<E> { match self { Ok(_) => None, Err(e) => Some(e) } }
    pub fn unwrap(self) -> T {
        match self { Ok(x) => x, Err(_) => panic!("called `Result::unwrap()` on an `Err` value") }
    }
    pub unsafe fn unwrap_unchecked(self) -> T {
        match self { Ok(x) => x, Err(_) => unsafe { ::std::hint::unreachable_unchecked() } }
    }
    pub fn unwrap_err(self) -> E {
        match self { Ok(_) => panic!("called `Result::unwrap_err()` on an `Ok` value"), Err(e) => e }
    }
    pub fn expect(self, msg: &str) -> T {
        match self { Ok(x) => x, Err(_) => panic!("called `Result::expect()` on an `Err` value") }
    }
    pub fn expect_err(self, msg: &str) -> E {
        match self { Ok(_) => panic!("called `Result::expect_err()` on an `Ok` value"), Err(e) => e }
    }
    pub fn unwrap_or(self, default: T) -> T { match self { Ok(x) => x, Err(_) => default } }
    pub fn as_ref(&self) -> Result<&T, &E> { match self { Ok(x) => Ok(x), Err(e) => Err(e) } }
    pub fn as_mut(&mut self) -> Result<&mut T, &mut E> { match self { Ok(x) => Ok(x), Err(e) => Err(e) } }
    pub fn map_err<F, O: FnOnce(E) -> F>(self, op: O) -> Result<T, F> { match self { Ok(x) => Ok(x), Err(e) => Err(op(e)) } }
    pub fn and_then<U, F: FnOnce(T) -> Result<U, E>>(self, f: F) -> Result<U, E> {
        match self { Ok(x) => f(x), Err(e) => Err(e) }
    }
    pub fn map<U, F: FnOnce(T) -> U>(self, f: F) -> Result<U, E> { match self { Ok(x) => Ok(f(x)), Err(e) => Err(e) } }
    pub fn unwrap_or_else<F: FnOnce(E) -> T>(self, op: F) -> T { match self { Ok(x) => x, Err(e) => op(e) } }
    pub fn map_or<U, F: FnOnce(T) -> U>(self, default: U, f: F) -> U { match self { Ok(x) => f(x), Err(_) => default } }
    pub fn or_else<F, O: FnOnce(E) -> Result<T, F>>(self, op: O) -> Result<T, F> { match self { Ok(x) => Ok(x), Err(e) => op(e) } }
}
