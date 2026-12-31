// The same for integers. The bodies are typed for the types of a call.

pub fn checked<A, B>(x: A) -> Result<B, ::std::num::TryFromIntError> {
    let y: B = x as B;
    if y as A == x && (y < 0) == (x < 0) { Ok(y) } else { Err(::std::num::TryFromIntError(())) }
}
// `A` has a `From` into `B`.
pub fn always<A, B>(x: A) -> Result<B, ::std::convert::Infallible> { Ok(x as B) }
