pub trait Copy {}
pub trait Send {}
pub trait Sync {}
pub trait Unpin {}
// The pointer has a target that is `Unpin`.
pub trait UnpinTarget {}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PhantomPinned;
