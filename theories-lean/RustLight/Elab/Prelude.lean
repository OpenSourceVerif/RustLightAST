import RustLight.Frontend.Parser

/-!
# The standard library in Rust

Isabelle does not have this file. These items are in the tables of every crate,
under paths that begin with `::std`, where no item of a crate can be. A name of a
program means one of them only if the program has no item of that name. What the
functions need of the semantics is in `Elab/Library.lean`; the functions of
`::std::intrinsics` do not exist in Rust.
-/

namespace RustLight

def prelude_source : String := r#"
mod option {
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
    pub enum Option<T> { None, Some(T) }

    impl<T> Option<T> {
        pub fn is_some(&self) -> bool { match self { Some(_) => true, None => false } }
        pub fn is_none(&self) -> bool { match self { Some(_) => false, None => true } }
        pub fn unwrap(self) -> T {
            match self { Some(x) => x, None => panic!("called `Option::unwrap()` on a `None` value") }
        }
        pub fn unwrap_or(self, default: T) -> T { match self { Some(x) => x, None => default } }
        pub fn as_ref(&self) -> Option<&T> { match self { Some(x) => Some(x), None => None } }
        pub fn as_mut(&mut self) -> Option<&mut T> { match self { Some(x) => Some(x), None => None } }
        pub fn take(&mut self) -> Option<T> { ::std::mem::replace(self, None) }
        pub fn replace(&mut self, value: T) -> Option<T> { ::std::mem::replace(self, Some(value)) }
        pub fn insert(&mut self, value: T) -> &mut T {
            *self = Some(value);
            match self { Some(x) => x, None => unreachable!() }
        }
        pub fn map<U, F: FnOnce(T) -> U>(self, f: F) -> Option<U> { match self { Some(x) => Some(f(x)), None => None } }
        pub fn and_then<U, F: FnOnce(T) -> Option<U>>(self, f: F) -> Option<U> { match self { Some(x) => f(x), None => None } }
        pub fn unwrap_or_else<F: FnOnce() -> T>(self, f: F) -> T { match self { Some(x) => x, None => f() } }
        pub unsafe fn unwrap_unchecked(self) -> T {
            match self { Some(x) => x, None => unsafe { ::std::hint::unreachable_unchecked() } }
        }
        pub fn ok_or<E>(self, e: E) -> Result<T, E> { match self { Some(x) => Ok(x), None => Err(e) } }
        pub fn ok_or_else<E, F: FnOnce() -> E>(self, f: F) -> Result<T, E> { match self { Some(x) => Ok(x), None => Err(f()) } }
        pub fn is_some_and<F: FnOnce(T) -> bool>(self, f: F) -> bool { match self { Some(x) => f(x), None => false } }
        pub fn is_none_or<F: FnOnce(T) -> bool>(self, f: F) -> bool { match self { Some(x) => f(x), None => true } }
        pub fn map_or<U, F: FnOnce(T) -> U>(self, default: U, f: F) -> U { match self { Some(x) => f(x), None => default } }
        pub fn map_or_else<U, D: FnOnce() -> U, F: FnOnce(T) -> U>(self, default: D, f: F) -> U {
            match self { Some(x) => f(x), None => default() }
        }
        pub fn and<U>(self, other: Option<U>) -> Option<U> { match self { Some(_) => other, None => None } }
        pub fn or(self, other: Option<T>) -> Option<T> { match self { Some(x) => Some(x), None => other } }
        pub fn or_else<F: FnOnce() -> Option<T>>(self, f: F) -> Option<T> { match self { Some(x) => Some(x), None => f() } }
        pub fn xor(self, other: Option<T>) -> Option<T> {
            match (self, other) { (Some(a), None) => Some(a), (None, Some(b)) => Some(b), _ => None }
        }
        pub fn filter<P: FnOnce(&T) -> bool>(self, predicate: P) -> Option<T> {
            match self { Some(x) => if predicate(&x) { Some(x) } else { None }, None => None }
        }
        pub fn zip<U>(self, other: Option<U>) -> Option<(T, U)> { match (self, other) { (Some(a), Some(b)) => Some((a, b)), _ => None } }
        pub fn get_or_insert(&mut self, value: T) -> &mut T {
            if self.is_none() { *self = Some(value); }
            match self { Some(x) => x, None => unreachable!() }
        }
        pub fn get_or_insert_with<F: FnOnce() -> T>(&mut self, f: F) -> &mut T {
            if self.is_none() { *self = Some(f()); }
            match self { Some(x) => x, None => unreachable!() }
        }
        pub fn take_if<P: FnOnce(&mut T) -> bool>(&mut self, predicate: P) -> Option<T> {
            let taken: bool = match self { Some(x) => predicate(x), None => false };
            if taken { self.take() } else { None }
        }
        pub fn into_iter(self) -> IntoIter<T> { IntoIter { item: self } }
        pub fn iter(&self) -> IntoIter<&T> { self.as_ref().into_iter() }
        pub fn iter_mut(&mut self) -> IntoIter<&mut T> { self.as_mut().into_iter() }
        pub fn as_slice(&self) -> &[T] { match self { Some(x) => ::std::slice::from_ref(x), None => &[] } }
        pub fn as_mut_slice(&mut self) -> &mut [T] { match self { Some(x) => ::std::slice::from_mut(x), None => &mut [] } }
    }

    // Also what `iter` and `iter_mut` give, where the item is a reference.
    pub struct IntoIter<T> { item: Option<T> }
    impl<T> Iterator for IntoIter<T> {
        type Item = T;
        fn next(&mut self) -> Option<T> { self.item.take() }
        fn next_back(&mut self) -> Option<T> { self.item.take() }
        fn len(&self) -> usize { if self.item.is_some() { 1 } else { 0 } }
        fn size_hint(&self) -> (usize, Option<usize>) { (self.len(), Some(self.len())) }
        fn trusted_len(&self) -> Option<usize> { Some(self.len()) }
    }
    impl<T: Default> Option<T> {
        pub fn unwrap_or_default(self) -> T { match self { Some(x) => x, None => <T as Default>::default() } }
    }
    impl<T: Copy> Option<&T> {
        pub fn copied(self) -> Option<T> { match self { Some(x) => Some(*x), None => None } }
    }
    impl<T: Copy> Option<&mut T> {
        pub fn copied__2(self) -> Option<T> { match self { Some(x) => Some(*x), None => None } }
    }
    impl<T: Clone> Option<&T> {
        pub fn cloned(self) -> Option<T> { match self { Some(x) => Some(x.clone()), None => None } }
    }
    impl<T: Clone> Option<&mut T> {
        pub fn cloned__2(self) -> Option<T> { match self { Some(x) => Some(x.clone()), None => None } }
    }
    impl<T> Option<Option<T>> {
        pub fn flatten(self) -> Option<T> { match self { Some(x) => x, None => None } }
    }
    impl<T, E> Option<Result<T, E>> {
        pub fn transpose(self) -> Result<Option<T>, E> {
            match self { Some(Ok(x)) => Ok(Some(x)), Some(Err(e)) => Err(e), None => Ok(None) }
        }
    }
    impl<T, U> Option<(T, U)> {
        pub fn unzip(self) -> (Option<T>, Option<U>) { match self { Some((a, b)) => (Some(a), Some(b)), None => (None, None) } }
    }

    impl<T> Default for Option<T> { fn default() -> Option<T> { None } }
}

mod result {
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
}

mod ops {
    pub trait Drop { fn drop(&mut self); }
    // Their functions are found by themselves, see `Env.register_impl`.
    pub trait Deref {}
    pub trait DerefMut {}
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct Range<T> { pub start: T, pub end: T }
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct RangeInclusive<T> { start: T, end: T, exhausted: bool }
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct RangeFrom<T> { pub start: T }
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct RangeTo<T> { pub end: T }
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct RangeToInclusive<T> { pub end: T }
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct RangeFull {}
}

// The bodies here are typed for the types of a call, see `CheckInstance.typed_directly`.
mod iter {
    // An `impl Iterator` gets these functions, see `Env.settle_impl`. `Self::Pointee` is
    // `T` if the items are `&T`; without it the function is left out. `trusted_len` is not
    // in Rust: how many items follow, if it is an iterator of which `collect` believes that.
    // The names of the type parameters are those that an `impl` will not have.
    pub trait Iterator {
        fn size_hint(&self) -> (usize, ::std::option::Option<usize>) { (0, ::std::option::Option::None) }
        fn trusted_len(&self) -> ::std::option::Option<usize> { ::std::option::Option::None }
        fn fold<IterB, IterF: FnMut(IterB, Self::Item) -> IterB>(mut self, init: IterB, mut f: IterF) -> IterB {
            let mut acc: IterB = init;
            while let ::std::option::Option::Some(x) = self.next() { acc = f(acc, x); }
            acc
        }
        fn for_each<IterF: FnMut(Self::Item)>(mut self, mut f: IterF) {
            while let ::std::option::Option::Some(x) = self.next() { f(x); }
        }
        fn count(mut self) -> usize {
            let mut n: usize = 0;
            while let ::std::option::Option::Some(_) = self.next() { n += 1; }
            n
        }
        fn last(mut self) -> ::std::option::Option<Self::Item> {
            let mut last = ::std::option::Option::None;
            while let ::std::option::Option::Some(x) = self.next() { last = ::std::option::Option::Some(x); }
            last
        }
        fn nth(&mut self, n: usize) -> ::std::option::Option<Self::Item> {
            let mut i: usize = 0;
            while i < n {
                if self.next().is_none() { return ::std::option::Option::None; }
                i += 1;
            }
            self.next()
        }
        fn find<IterP: FnMut(&Self::Item) -> bool>(&mut self, mut predicate: IterP) -> ::std::option::Option<Self::Item> {
            while let ::std::option::Option::Some(x) = self.next() { if predicate(&x) { return ::std::option::Option::Some(x); } }
            ::std::option::Option::None
        }
        fn find_map<IterB, IterF: FnMut(Self::Item) -> ::std::option::Option<IterB>>(&mut self, mut f: IterF) -> ::std::option::Option<IterB> {
            while let ::std::option::Option::Some(x) = self.next() {
                if let ::std::option::Option::Some(b) = f(x) { return ::std::option::Option::Some(b); }
            }
            ::std::option::Option::None
        }
        fn all<IterF: FnMut(Self::Item) -> bool>(&mut self, mut f: IterF) -> bool {
            while let ::std::option::Option::Some(x) = self.next() { if !f(x) { return false; } }
            true
        }
        fn any<IterF: FnMut(Self::Item) -> bool>(&mut self, mut f: IterF) -> bool {
            while let ::std::option::Option::Some(x) = self.next() { if f(x) { return true; } }
            false
        }
        fn position<IterP: FnMut(Self::Item) -> bool>(&mut self, mut predicate: IterP) -> ::std::option::Option<usize> {
            let mut i: usize = 0;
            while let ::std::option::Option::Some(x) = self.next() {
                if predicate(x) { return ::std::option::Option::Some(i); }
                i += 1;
            }
            ::std::option::Option::None
        }
        fn by_ref(&mut self) -> &mut Self { self }
        fn sum<IterS>(self) -> IterS { ::std::iter::sum(self) }
        fn product<IterP>(self) -> IterP { ::std::iter::product(self) }
        fn collect(self) -> ::std::vec::Vec<Self::Item> { ::std::iter::collect(self) }
        fn enumerate(self) -> ::std::iter::Enumerate<Self, Self::Item> {
            ::std::iter::Enumerate { iter: self, count: 0, marker: ::std::marker::PhantomData }
        }
        fn rev(self) -> ::std::iter::Rev<Self, Self::Item> { ::std::iter::rev(self) }
        fn map<IterB, IterF: FnMut(Self::Item) -> IterB>(self, f: IterF) -> ::std::iter::Map<Self, IterF, IterB> {
            ::std::iter::Map { iter: self, f, marker: ::std::marker::PhantomData }
        }
        fn filter<IterP: FnMut(&Self::Item) -> bool>(self, predicate: IterP) -> ::std::iter::Filter<Self, IterP, Self::Item> {
            ::std::iter::Filter { iter: self, predicate, marker: ::std::marker::PhantomData }
        }
        fn filter_map<IterB, IterF: FnMut(Self::Item) -> ::std::option::Option<IterB>>(self, f: IterF)
            -> ::std::iter::FilterMap<Self, IterF, IterB> {
            ::std::iter::FilterMap { iter: self, f, marker: ::std::marker::PhantomData }
        }
        fn copied(self) -> ::std::iter::Copied<Self, Self::Pointee> where Self::Pointee: ::std::marker::Copy {
            ::std::iter::Copied { iter: self, marker: ::std::marker::PhantomData }
        }
        fn cloned(self) -> ::std::iter::Cloned<Self, Self::Pointee> where Self::Pointee: ::std::clone::Clone {
            ::std::iter::Cloned { iter: self, marker: ::std::marker::PhantomData }
        }
    }
    pub trait DoubleEndedIterator {}
    pub trait Step {
        fn forward(start: Self, count: usize) -> Self;
        fn backward(start: Self, count: usize) -> Self;
        // for `start <= end`
        fn steps_between(start: Self, end: Self) -> usize;
    }
    impl Step for char {
        fn forward(start: char, count: usize) -> char {
            let n: u32 = start as u32 + count as u32;
            unsafe { ::std::mem::transmute::<u32, char>(if (start as u32) < 0xD800 && n >= 0xD800 { n + 0x800 } else { n }) }
        }
        fn backward(start: char, count: usize) -> char {
            let n: u32 = start as u32 - count as u32;
            unsafe { ::std::mem::transmute::<u32, char>(if start as u32 >= 0xE000 && n < 0xE000 { n - 0x800 } else { n }) }
        }
        fn steps_between(start: char, end: char) -> usize {
            let n: usize = end as usize - start as usize;
            if (start as u32) < 0xD800 && end as u32 >= 0xE000 { n - 0x800 } else { n }
        }
    }

    pub fn sum<I, S>(mut iter: I) -> S {
        let mut acc: S = 0;
        while let Some(x) = iter.next() { acc = acc + x; }
        acc
    }
    pub fn product<I, S>(mut iter: I) -> S {
        let mut acc: S = 1;
        while let Some(x) = iter.next() { acc = acc * x; }
        acc
    }
    pub fn collect<I, T>(mut iter: I) -> Vec<T> {
        let mut v: Vec<T> = match iter.trusted_len() { Some(n) => Vec::with_capacity(n), None => Vec::new() };
        while let Some(x) = iter.next() {
            if v.len() == v.capacity() { v.reserve(iter.size_hint().0.saturating_add(1)); }
            v.push(x);
        }
        v
    }
    pub fn extend_copies<T, I>(v: &mut Vec<T>, iter: I) { ::std::iter::extend(v, iter.into_iter().copied()) }
    pub fn extend<T, I>(v: &mut Vec<T>, iter: I) {
        let mut iter = iter.into_iter();
        match iter.trusted_len() { Some(n) => v.reserve(n), None => {} }
        while let Some(x) = iter.next() {
            if v.len() == v.capacity() { v.reserve(iter.size_hint().0.saturating_add(1)); }
            v.push(x);
        }
    }
    // The branch is there to be typed: the iterator has an end to go back from.
    pub fn rev<I, T>(mut iter: I) -> Rev<I, T> {
        if false { iter.next_back(); }
        Rev { iter, marker: ::std::marker::PhantomData }
    }

    impl<T: Step> ::std::iter::Iterator for ::std::ops::Range<T> {
        type Item = T;
        fn next(&mut self) -> Option<T> {
            if self.start < self.end {
                let x: T = self.start;
                self.start = <T as Step>::forward(x, 1);
                Some(x)
            } else { None }
        }
        fn next_back(&mut self) -> Option<T> {
            if self.start < self.end {
                self.end = <T as Step>::backward(self.end, 1);
                Some(self.end)
            } else { None }
        }
        fn len(&self) -> usize {
            if self.start < self.end { <T as Step>::steps_between(self.start, self.end) } else { 0 }
        }
        fn size_hint(&self) -> (usize, Option<usize>) { (self.len(), Some(self.len())) }
        fn trusted_len(&self) -> Option<usize> { Some(self.len()) }
    }
    impl<T> ::std::ops::Range<T> {
        pub fn contains(&self, item: &T) -> bool { self.start <= *item && *item < self.end }
        pub fn is_empty(&self) -> bool { !(self.start < self.end) }
    }
    impl<T: Step> ::std::iter::Iterator for ::std::ops::RangeFrom<T> {
        type Item = T;
        fn next(&mut self) -> Option<T> {
            let x: T = self.start;
            self.start = <T as Step>::forward(x, 1);
            Some(x)
        }
    }
    impl<T: Step> ::std::iter::Iterator for ::std::ops::RangeInclusive<T> {
        type Item = T;
        fn next(&mut self) -> Option<T> {
            if self.exhausted || self.start > self.end { return None; }
            let x: T = self.start;
            if x < self.end { self.start = <T as Step>::forward(x, 1); } else { self.exhausted = true; }
            Some(x)
        }
        fn next_back(&mut self) -> Option<T> {
            if self.exhausted || self.start > self.end { return None; }
            let x: T = self.end;
            if self.start < x { self.end = <T as Step>::backward(x, 1); } else { self.exhausted = true; }
            Some(x)
        }
        fn len(&self) -> usize {
            if self.exhausted || self.start > self.end { 0 } else { <T as Step>::steps_between(self.start, self.end) + 1 }
        }
        fn size_hint(&self) -> (usize, Option<usize>) { (self.len(), Some(self.len())) }
        fn trusted_len(&self) -> Option<usize> { Some(self.len()) }
    }

    impl<T> ::std::ops::RangeInclusive<T> {
        pub fn contains(&self, item: &T) -> bool { self.start <= *item && *item <= self.end }
        pub fn is_empty(&self) -> bool { self.exhausted || !(self.start <= self.end) }
    }

    // The second parameter of these is the type of the items of `I`; Rust has `I::Item`.
    // `&mut I` as an iterator, see `Methods.of_reference`
    pub struct ByMut<'a, I, T> { iter: &'a mut I, marker: ::std::marker::PhantomData<T> }
    pub fn by_mut<'a, I, T>(iter: &'a mut I) -> ByMut<'a, I, T> { ByMut { iter, marker: ::std::marker::PhantomData } }
    impl<'a, I, T> ::std::iter::Iterator for ByMut<'a, I, T> {
        type Item = T;
        fn next(&mut self) -> Option<T> { self.iter.next() }
        fn next_back(&mut self) -> Option<T> { self.iter.next_back() }
        fn len(&self) -> usize { self.iter.len() }
        fn size_hint(&self) -> (usize, Option<usize>) { self.iter.size_hint() }
        fn trusted_len(&self) -> Option<usize> { self.iter.trusted_len() }
    }
    pub struct Enumerate<I, T> { iter: I, count: usize, marker: ::std::marker::PhantomData<T> }
    impl<I, T> ::std::iter::Iterator for Enumerate<I, T> {
        type Item = (usize, T);
        fn next(&mut self) -> Option<(usize, T)> {
            match self.iter.next() {
                Some(x) => {
                    let i: usize = self.count;
                    self.count += 1;
                    Some((i, x))
                }
                None => None,
            }
        }
        fn next_back(&mut self) -> Option<(usize, T)> {
            match self.iter.next_back() {
                Some(x) => Some((self.count + self.iter.len(), x)),
                None => None,
            }
        }
        fn len(&self) -> usize { self.iter.len() }
        fn size_hint(&self) -> (usize, Option<usize>) { self.iter.size_hint() }
        fn trusted_len(&self) -> Option<usize> { self.iter.trusted_len() }
    }

    pub struct Rev<I, T> { iter: I, marker: ::std::marker::PhantomData<T> }
    impl<I, T> ::std::iter::Iterator for Rev<I, T> {
        type Item = T;
        fn next(&mut self) -> Option<T> { self.iter.next_back() }
        fn next_back(&mut self) -> Option<T> { self.iter.next() }
        fn len(&self) -> usize { self.iter.len() }
        fn size_hint(&self) -> (usize, Option<usize>) { self.iter.size_hint() }
        fn trusted_len(&self) -> Option<usize> { self.iter.trusted_len() }
    }

    pub struct Map<I, F, B> { iter: I, f: F, marker: ::std::marker::PhantomData<B> }
    impl<I, F, B> ::std::iter::Iterator for Map<I, F, B> {
        type Item = B;
        fn next(&mut self) -> Option<B> { match self.iter.next() { Some(x) => Some((self.f)(x)), None => None } }
        fn next_back(&mut self) -> Option<B> { match self.iter.next_back() { Some(x) => Some((self.f)(x)), None => None } }
        fn len(&self) -> usize { self.iter.len() }
        fn size_hint(&self) -> (usize, Option<usize>) { self.iter.size_hint() }
        fn trusted_len(&self) -> Option<usize> { self.iter.trusted_len() }
    }

    pub struct Filter<I, P, T> { iter: I, predicate: P, marker: ::std::marker::PhantomData<T> }
    impl<I, P, T> ::std::iter::Iterator for Filter<I, P, T> {
        type Item = T;
        fn next(&mut self) -> Option<T> {
            while let Some(x) = self.iter.next() { if (self.predicate)(&x) { return Some(x); } }
            None
        }
        fn next_back(&mut self) -> Option<T> {
            while let Some(x) = self.iter.next_back() { if (self.predicate)(&x) { return Some(x); } }
            None
        }
        fn size_hint(&self) -> (usize, Option<usize>) { (0, self.iter.size_hint().1) }
    }

    pub struct FilterMap<I, F, B> { iter: I, f: F, marker: ::std::marker::PhantomData<B> }
    impl<I, F, B> ::std::iter::Iterator for FilterMap<I, F, B> {
        type Item = B;
        fn next(&mut self) -> Option<B> {
            while let Some(x) = self.iter.next() { if let Some(b) = (self.f)(x) { return Some(b); } }
            None
        }
        fn next_back(&mut self) -> Option<B> {
            while let Some(x) = self.iter.next_back() { if let Some(b) = (self.f)(x) { return Some(b); } }
            None
        }
        fn size_hint(&self) -> (usize, Option<usize>) { (0, self.iter.size_hint().1) }
    }

    pub struct Copied<I, T> { iter: I, marker: ::std::marker::PhantomData<T> }
    impl<I, T> ::std::iter::Iterator for Copied<I, T> {
        type Item = T;
        fn next(&mut self) -> Option<T> { match self.iter.next() { Some(x) => Some(*x), None => None } }
        fn next_back(&mut self) -> Option<T> { match self.iter.next_back() { Some(x) => Some(*x), None => None } }
        fn len(&self) -> usize { self.iter.len() }
        fn size_hint(&self) -> (usize, Option<usize>) { self.iter.size_hint() }
        fn trusted_len(&self) -> Option<usize> { self.iter.trusted_len() }
    }
    pub struct Cloned<I, T> { iter: I, marker: ::std::marker::PhantomData<T> }
    impl<I, T> ::std::iter::Iterator for Cloned<I, T> {
        type Item = T;
        fn next(&mut self) -> Option<T> { match self.iter.next() { Some(x) => Some(x.clone()), None => None } }
        fn next_back(&mut self) -> Option<T> { match self.iter.next_back() { Some(x) => Some(x.clone()), None => None } }
        fn len(&self) -> usize { self.iter.len() }
        fn size_hint(&self) -> (usize, Option<usize>) { self.iter.size_hint() }
        fn trusted_len(&self) -> Option<usize> { self.iter.trusted_len() }
    }
}

mod clone {
    pub trait Clone {
        fn clone(&self) -> Self;
        fn clone_from(&mut self, source: &Self) { *self = source.clone(); }
    }
}

// `clone_from` for the types whose `Clone` is not written, see `CheckInstance.settle_clone`.
mod clone_from {
    pub fn any<T: Clone>(to: &mut T, source: &T) { *to = source.clone(); }
    pub fn vec<T: Clone>(to: &mut Vec<T>, source: &Vec<T>) {
        to.truncate(source.len());
        let (init, tail): (&[T], &[T]) = source.split_at(to.len());
        to.clone_from_slice(init);
        to.extend_from_slice(tail);
    }
    pub fn string(to: &mut String, source: &String) { ::std::clone_from::vec(&mut to.vec, &source.vec) }
    pub fn boxed<T: Clone>(to: &mut Box<T>, source: &Box<T>) { (**to).clone_from(&**source) }
    pub fn array<T: Clone, const N: usize>(to: &mut [T; N], source: &[T; N]) { to.clone_from_slice(source) }
    pub fn ref_cell<T: Clone>(to: &mut ::std::cell::RefCell<T>, source: &::std::cell::RefCell<T>) {
        to.get_mut().clone_from(&*source.borrow())
    }
    pub fn option<T: Clone>(to: &mut Option<T>, source: &Option<T>) {
        if let (Some(a), Some(b)) = (&mut *to, source) { a.clone_from(b); return; }
        *to = source.clone();
    }
    pub fn result<T: Clone, E: Clone>(to: &mut Result<T, E>, source: &Result<T, E>) {
        if let (Ok(a), Ok(b)) = (&mut *to, source) { a.clone_from(b); return; }
        if let (Err(a), Err(b)) = (&mut *to, source) { a.clone_from(b); return; }
        *to = source.clone();
    }
}

mod convert {
    // The implementations of `From`: `T::from(x)` and `x.into()` call the one that fits both types.
    pub fn same<T>(t: T) -> T { t }
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
    pub enum Infallible {}

    pub fn box_new<T>(t: T) -> Box<T> { Box::new(t) }
    pub fn box_vec<T>(v: Vec<T>) -> Box<[T]> { v.into_boxed_slice() }
    pub fn box_slice<T: Clone>(v: &[T]) -> Box<[T]> { v.to_vec().into_boxed_slice() }
    pub fn box_slice_mut<T: Clone>(v: &mut [T]) -> Box<[T]> { v.to_vec().into_boxed_slice() }
    pub fn box_array<T, const N: usize>(array: [T; N]) -> Box<[T]> { Box::new(array) }
    pub fn box_string(s: String) -> Box<str> { s.into_boxed_str() }
    pub fn box_str(s: &str) -> Box<str> { String::from(s).into_boxed_str() }

    pub fn rc_new<T>(t: T) -> ::std::rc::Rc<T> { ::std::rc::Rc::new(t) }
    pub fn rc_box<T: ?Sized>(v: Box<T>) -> ::std::rc::Rc<T> {
        unsafe {
            let p: *mut T = Box::into_raw(v);
            let layout: ::std::alloc::Layout = ::std::alloc::Layout::for_value(&*p);
            let rc: ::std::rc::Rc<T> = ::std::intrinsics::rc_from_place(p);
            if layout.size() != 0 { ::std::alloc::dealloc(p as *mut u8, layout); }
            rc
        }
    }
    pub fn rc_vec<T>(mut v: Vec<T>) -> ::std::rc::Rc<[T]> {
        unsafe {
            let rc: ::std::rc::Rc<[T]> = ::std::intrinsics::rc_from_place(v.as_slice());
            v.set_len(0);
            rc
        }
    }
    pub fn rc_slice<T: Clone>(v: &[T]) -> ::std::rc::Rc<[T]> { ::std::convert::rc_vec(v.to_vec()) }
    pub fn rc_slice_mut<T: Clone>(v: &mut [T]) -> ::std::rc::Rc<[T]> { ::std::convert::rc_vec(v.to_vec()) }
    pub fn rc_array<T, const N: usize>(v: [T; N]) -> ::std::rc::Rc<[T]> { ::std::rc::Rc::new(v) }
    pub fn rc_string(v: String) -> ::std::rc::Rc<str> { ::std::convert::rc_str(v.as_str()) }
    pub fn rc_str(v: &str) -> ::std::rc::Rc<str> { unsafe { ::std::intrinsics::rc_from_place(v) } }

    pub fn vec_string(string: String) -> Vec<u8> { string.into_bytes() }
    pub fn vec_str(s: &str) -> Vec<u8> { String::from(s).into_bytes() }

    pub fn string_str(s: &str) -> String {
        let mut t: String = String::with_capacity(s.len());
        t.push_str(s);
        t
    }
    pub fn string_mut_str(s: &mut str) -> String { ::std::convert::string_str(s) }
    pub fn string_string(s: &String) -> String { s.clone() }
    pub fn string_char(c: char) -> String { let mut s: String = String::new(); s.push(c); s }
    pub fn string_box(s: Box<str>) -> String { s.into_string() }

    pub fn option_new<T>(val: T) -> Option<T> { Some(val) }
    pub fn cell_new<T>(t: T) -> ::std::cell::Cell<T> { ::std::cell::Cell::new(t) }
    pub fn unsafe_cell_new<T>(t: T) -> ::std::cell::UnsafeCell<T> { ::std::cell::UnsafeCell::new(t) }
    pub fn ref_cell_new<T>(t: T) -> ::std::cell::RefCell<T> { ::std::cell::RefCell::new(t) }
    pub fn once_cell_new<T>(value: T) -> ::std::cell::OnceCell<T> { ::std::cell::OnceCell::from_value(value) }
    pub fn pin_box<T: ?Sized>(boxed: Box<T>) -> ::std::pin::Pin<Box<T>> { unsafe { ::std::pin::Pin::new_unchecked(boxed) } }

    pub fn non_null_ref<T: ?Sized>(r: &T) -> ::std::ptr::NonNull<T> { ::std::ptr::NonNull::from_ref(r) }
    pub fn non_null_mut<T: ?Sized>(r: &mut T) -> ::std::ptr::NonNull<T> { ::std::ptr::NonNull::from_mut(r) }
}

// The implementations of `TryFrom`, as in `convert`: `T::try_from(x)` and `x.try_into()` call the one
// that fits.
mod try_from {
    pub fn slice<T: Copy, const N: usize>(slice: &[T]) -> Result<[T; N], ::std::array::TryFromSliceError> {
        match slice.as_array::<N>() { Some(array) => Ok(*array), None => Err(::std::array::TryFromSliceError(())) }
    }
    pub fn slice_mut<T: Copy, const N: usize>(slice: &mut [T]) -> Result<[T; N], ::std::array::TryFromSliceError> {
        match slice.as_array::<N>() { Some(array) => Ok(*array), None => Err(::std::array::TryFromSliceError(())) }
    }
    pub fn slice_ref<T, const N: usize>(slice: &[T]) -> Result<&[T; N], ::std::array::TryFromSliceError> {
        match slice.as_array::<N>() { Some(array) => Ok(array), None => Err(::std::array::TryFromSliceError(())) }
    }
    pub fn slice_ref_mut<T, const N: usize>(slice: &mut [T]) -> Result<&mut [T; N], ::std::array::TryFromSliceError> {
        match slice.as_mut_array::<N>() { Some(array) => Ok(array), None => Err(::std::array::TryFromSliceError(())) }
    }
    pub fn vec<T, const N: usize>(mut vec: Vec<T>) -> Result<[T; N], Vec<T>> {
        if vec.len() != N { return Err(vec); }
        unsafe {
            vec.set_len(0);
            Ok(::std::ptr::read(vec.as_ptr() as *const [T; N]))
        }
    }
    pub fn boxed_slice<T, const N: usize>(slice: Box<[T]>) -> Result<Box<[T; N]>, Box<[T]>> {
        if slice.len() != N { return Err(slice); }
        Ok(unsafe { Box::from_raw(Box::into_raw(slice) as *mut [T; N]) })
    }
}

// The same for integers. The bodies are typed for the types of a call.
mod try_from_int {
    pub fn checked<A, B>(x: A) -> Result<B, ::std::num::TryFromIntError> {
        let y: B = x as B;
        if y as A == x && (y < 0) == (x < 0) { Ok(y) } else { Err(::std::num::TryFromIntError(())) }
    }
    // `A` has a `From` into `B`.
    pub fn always<A, B>(x: A) -> Result<B, ::std::convert::Infallible> { Ok(x as B) }
}

mod cmp {
    pub trait PartialEq {
        fn eq(&self, other: &Self) -> bool;
        fn ne(&self, other: &Self) -> bool { !self.eq(other) }
    }
    pub trait Eq: PartialEq {}

    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
    pub enum Ordering { Less = -1, Equal = 0, Greater = 1 }

    impl Ordering {
        pub fn is_eq(self) -> bool { self == ::std::cmp::Ordering::Equal }
        pub fn is_ne(self) -> bool { self != ::std::cmp::Ordering::Equal }
        pub fn is_lt(self) -> bool { self == ::std::cmp::Ordering::Less }
        pub fn is_gt(self) -> bool { self == ::std::cmp::Ordering::Greater }
        pub fn is_le(self) -> bool { self != ::std::cmp::Ordering::Greater }
        pub fn is_ge(self) -> bool { self != ::std::cmp::Ordering::Less }
        pub fn reverse(self) -> ::std::cmp::Ordering {
            match self {
                ::std::cmp::Ordering::Less => ::std::cmp::Ordering::Greater,
                ::std::cmp::Ordering::Equal => ::std::cmp::Ordering::Equal,
                ::std::cmp::Ordering::Greater => ::std::cmp::Ordering::Less,
            }
        }
        pub fn then(self, other: ::std::cmp::Ordering) -> ::std::cmp::Ordering {
            match self { ::std::cmp::Ordering::Equal => other, _ => self }
        }
        pub fn then_with<F: FnOnce() -> ::std::cmp::Ordering>(self, f: F) -> ::std::cmp::Ordering {
            match self { ::std::cmp::Ordering::Equal => f(), _ => self }
        }
    }

    pub trait PartialOrd: PartialEq {
        fn partial_cmp(&self, other: &Self) -> Option<::std::cmp::Ordering>;
        fn lt(&self, other: &Self) -> bool { match self.partial_cmp(other) { Some(o) => o.is_lt(), None => false } }
        fn le(&self, other: &Self) -> bool { match self.partial_cmp(other) { Some(o) => o.is_le(), None => false } }
        fn gt(&self, other: &Self) -> bool { match self.partial_cmp(other) { Some(o) => o.is_gt(), None => false } }
        fn ge(&self, other: &Self) -> bool { match self.partial_cmp(other) { Some(o) => o.is_ge(), None => false } }
    }
    pub trait Ord: Eq + PartialOrd {
        fn cmp(&self, other: &Self) -> ::std::cmp::Ordering;
        fn max(self, other: Self) -> Self { if other < self { self } else { other } }
        fn min(self, other: Self) -> Self { if other < self { other } else { self } }
    }

    pub fn max<T: Ord>(a: T, b: T) -> T { if b < a { a } else { b } }
    pub fn min<T: Ord>(a: T, b: T) -> T { if b < a { b } else { a } }

    // Slices of bytes are ordered as a whole: all that both have is read.
    pub fn read_bytes<T>(a: &[T], b: &[T]) {
        if ::std::mem::size_of::<T>() == 1 {
            let mut i: usize = 0;
            while i < a.len() && i < b.len() {
                unsafe {
                    let _left: u8 = ::std::ptr::read(a.as_ptr().add(i) as *const u8);
                    let _right: u8 = ::std::ptr::read(b.as_ptr().add(i) as *const u8);
                }
                i += 1;
            }
        }
    }
    pub fn order_slices<T>(a: &[T], b: &[T]) -> ::std::cmp::Ordering {
        ::std::cmp::read_bytes(a, b);
        let mut i: usize = 0;
        while i < a.len() && i < b.len() {
            let o = a[i].cmp(&b[i]);
            if o.is_ne() { return o; }
            i += 1;
        }
        a.len().cmp(&b.len())
    }
    pub fn order_slices_partly<T>(a: &[T], b: &[T]) -> Option<::std::cmp::Ordering> {
        ::std::cmp::read_bytes(a, b);
        let mut i: usize = 0;
        while i < a.len() && i < b.len() {
            let o = a[i].partial_cmp(&b[i]);
            if o != Some(::std::cmp::Ordering::Equal) { return o; }
            i += 1;
        }
        a.len().partial_cmp(&b.len())
    }

    pub fn slices<T, U>(a: &[T], b: &[U]) -> bool {
        if a.len() != b.len() { return false; }
        let mut i: usize = 0;
        while i < a.len() {
            if a[i] != b[i] { return false; }
            i += 1;
        }
        true
    }
    // Slices of numbers are compared as a whole: all of them are read.
    pub fn numbers<T>(a: &[T], b: &[T]) -> bool {
        if a.len() != b.len() { return false; }
        let mut same: bool = true;
        let mut i: usize = 0;
        while i < a.len() {
            if a[i] != b[i] { same = false; }
            i += 1;
        }
        same
    }
    // The same for `bool` and `char`, which are not looked at as such.
    pub fn numbers_as<T, U>(a: &[T], b: &[T]) -> bool {
        unsafe {
            let left: &[U] = ::std::slice::from_raw_parts(a.as_ptr() as *const U, a.len());
            let right: &[U] = ::std::slice::from_raw_parts(b.as_ptr() as *const U, b.len());
            ::std::cmp::numbers(left, right)
        }
    }
    pub fn strings(a: &str, b: &str) -> bool { ::std::cmp::numbers(a.as_bytes(), b.as_bytes()) }

COMPARED}

mod marker {
    pub trait Copy {}
    pub trait Send {}
    pub trait Sync {}
    pub trait Unpin {}
    // The pointer has a target that is `Unpin`.
    pub trait UnpinTarget {}
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct PhantomPinned;
}

mod default {
    pub trait Default { fn default() -> Self; }

    impl Default for () { fn default() -> () { () } }
    impl Default for bool { fn default() -> bool { false } }
    impl Default for u8 { fn default() -> u8 { 0 } }
    impl Default for u16 { fn default() -> u16 { 0 } }
    impl Default for u32 { fn default() -> u32 { 0 } }
    impl Default for u64 { fn default() -> u64 { 0 } }
    impl Default for u128 { fn default() -> u128 { 0 } }
    impl Default for usize { fn default() -> usize { 0 } }
    impl Default for i8 { fn default() -> i8 { 0 } }
    impl Default for i16 { fn default() -> i16 { 0 } }
    impl Default for i32 { fn default() -> i32 { 0 } }
    impl Default for i64 { fn default() -> i64 { 0 } }
    impl Default for i128 { fn default() -> i128 { 0 } }
    impl Default for isize { fn default() -> isize { 0 } }
    impl<T: Default> Default for Box<T> { fn default() -> Box<T> { Box::new(<T as Default>::default()) } }
}

mod mem {
    // The number of a variant.
    #[derive(Debug)]
    pub struct Discriminant<T> { number: isize, marker: ::std::marker::PhantomData<T> }
    impl<T> PartialEq for Discriminant<T> { fn eq(&self, other: &Discriminant<T>) -> bool { self.number == other.number } }
    impl<T> Eq for Discriminant<T> {}
    impl<T> Clone for Discriminant<T> { fn clone(&self) -> Discriminant<T> { *self } }
    impl<T> Copy for Discriminant<T> {}
    pub fn discriminant<T>(v: &T) -> Discriminant<T> {
        Discriminant { number: ::std::intrinsics::variant_of(v), marker: ::std::marker::PhantomData }
    }
    pub fn drop<T>(_x: T) {}
    pub fn take<T: Default>(dest: &mut T) -> T { ::std::mem::replace(dest, <T as Default>::default()) }

    impl<T> MaybeUninit<T> {
        pub unsafe fn assume_init_read(&self) -> T { unsafe { ::std::ptr::read(self.as_ptr()) } }
        pub unsafe fn assume_init_drop(&mut self) { unsafe { ::std::ptr::drop_in_place(self.as_mut_ptr()) } }
    }
    impl<T> [::std::mem::MaybeUninit<T>] {
        pub unsafe fn assume_init_ref(&self) -> &[T] { unsafe { &*(self as *const [::std::mem::MaybeUninit<T>] as *const [T]) } }
        pub unsafe fn assume_init_mut(&mut self) -> &mut [T] { unsafe { &mut *(self as *mut [::std::mem::MaybeUninit<T>] as *mut [T]) } }
        pub fn write_copy_of_slice(&mut self, src: &[T]) -> &mut [T] where T: Copy {
            unsafe {
                self.copy_from_slice(::std::slice::from_raw_parts(src.as_ptr() as *const ::std::mem::MaybeUninit<T>, src.len()));
                self.assume_init_mut()
            }
        }
        pub fn write_clone_of_slice(&mut self, src: &[T]) -> &mut [T] where T: Clone {
            if self.len() != src.len() { panic!("destination and source slices have different lengths"); }
            let mut i: usize = 0;
            while i < src.len() {
                self[i].write(src[i].clone());
                i += 1;
            }
            unsafe { self.assume_init_mut() }
        }
    }
}

mod ffi {
    #[repr(u8)]
    pub enum c_void { A, B }
}

mod hint {
    pub unsafe fn assert_unchecked(cond: bool) { if !cond { unsafe { ::std::hint::unreachable_unchecked() } } }
    pub fn black_box<T>(dummy: T) -> T { dummy }
}

// `f__2`, `f__3` and `f__4` are the function `f` for other types: the first one that fits is taken.
mod pin {
    #[repr(transparent)]
    #[derive(Clone, Copy)]
    pub struct Pin<P> { pointer: P }

    impl<P> Pin<P> {
        pub fn new(pointer: P) -> Pin<P> where P: ::std::marker::UnpinTarget { Pin { pointer } }
        pub unsafe fn new_unchecked(pointer: P) -> Pin<P> { Pin { pointer } }
        pub fn into_inner(pin: Pin<P>) -> P where P: ::std::marker::UnpinTarget { pin.pointer }
        pub unsafe fn into_inner_unchecked(pin: Pin<P>) -> P { pin.pointer }
    }
    impl<'a, T: ?Sized> Pin<&'a T> {
        pub fn get_ref(self) -> &'a T { self.pointer }
        pub unsafe fn map_unchecked<U, F: FnOnce(&T) -> &U>(self, func: F) -> Pin<&'a U> { Pin { pointer: func(self.pointer) } }
        pub fn as_ref(&self) -> Pin<&T> { Pin { pointer: &*self.pointer } }
        pub fn deref(&self) -> &T { &*self.pointer }
    }
    impl<'a, T: ?Sized> Pin<&'a mut T> {
        pub fn get_mut(self) -> &'a mut T where T: Unpin { self.pointer }
        pub unsafe fn get_unchecked_mut(self) -> &'a mut T { self.pointer }
        pub fn into_ref(self) -> Pin<&'a T> { Pin { pointer: self.pointer } }
        pub unsafe fn map_unchecked_mut<U, F: FnOnce(&mut T) -> &mut U>(self, func: F) -> Pin<&'a mut U> {
            Pin { pointer: func(self.pointer) }
        }
        pub fn deref__2(&self) -> &T { &*self.pointer }
        pub fn deref_mut(&mut self) -> &mut T { &mut *self.pointer }
        pub fn as_ref__2(&self) -> Pin<&T> { Pin { pointer: &*self.pointer } }
        pub fn as_mut(&mut self) -> Pin<&mut T> { Pin { pointer: &mut *self.pointer } }
    }
    impl<T: ?Sized> Pin<Box<T>> {
        pub fn deref__3(&self) -> &T { &*self.pointer }
        pub fn deref_mut__2(&mut self) -> &mut T { &mut *self.pointer }
        pub fn as_ref__3(&self) -> Pin<&T> { Pin { pointer: &*self.pointer } }
        pub fn as_mut__2(&mut self) -> Pin<&mut T> { Pin { pointer: &mut *self.pointer } }
    }
    impl<T: ?Sized> Pin<::std::rc::Rc<T>> {
        pub fn deref__4(&self) -> &T { &*self.pointer }
        pub fn as_ref__4(&self) -> Pin<&T> { Pin { pointer: &*self.pointer } }
    }
    impl<'a, T> Pin<&'a mut T> {
        pub fn set(&mut self, value: T) { *self.pointer = value; }
    }
    impl<T> Pin<Box<T>> {
        pub fn set__2(&mut self, value: T) { *self.pointer = value; }
    }
}

mod boxed {
    impl<T> Box<T> {
        pub fn pin(x: T) -> ::std::pin::Pin<Box<T>> { unsafe { ::std::pin::Pin::new_unchecked(Box::new(x)) } }
        pub fn new_uninit() -> Box<::std::mem::MaybeUninit<T>> { Box::new(::std::mem::MaybeUninit::uninit()) }
        pub fn new_zeroed() -> Box<::std::mem::MaybeUninit<T>> {
            let mut b: Box<::std::mem::MaybeUninit<T>> = Box::new(::std::mem::MaybeUninit::uninit());
            unsafe { ::std::ptr::write_bytes((*b).as_mut_ptr(), 0, 1); }
            b
        }
    }
    impl<T> Box<[T]> {
        pub fn new_uninit_slice(len: usize) -> Box<[::std::mem::MaybeUninit<T>]> {
            let mut v: Vec<::std::mem::MaybeUninit<T>> = Vec::with_capacity(len);
            unsafe { v.set_len(len); }
            v.into_boxed_slice()
        }
        pub fn new_zeroed_slice(len: usize) -> Box<[::std::mem::MaybeUninit<T>]> {
            let mut v: Box<[::std::mem::MaybeUninit<T>]> = Box::new_uninit_slice(len);
            unsafe { v.as_mut_ptr().write_bytes(0, len); }
            v
        }
    }
    impl<T> Box<::std::mem::MaybeUninit<T>> {
        pub unsafe fn assume_init(self) -> Box<T> { unsafe { Box::from_raw(Box::into_raw(self) as *mut T) } }
        pub fn write(mut boxed: Box<::std::mem::MaybeUninit<T>>, value: T) -> Box<T> {
            (*boxed).write(value);
            unsafe { boxed.assume_init() }
        }
    }
    impl<T> Box<[::std::mem::MaybeUninit<T>]> {
        pub unsafe fn assume_init__2(self) -> Box<[T]> { unsafe { Box::from_raw(Box::into_raw(self) as *mut [T]) } }
    }
    impl<T: ?Sized> Box<T> {
        pub fn into_pin(boxed: Box<T>) -> ::std::pin::Pin<Box<T>> { unsafe { ::std::pin::Pin::new_unchecked(boxed) } }
    }
}

mod alloc {
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct LayoutError;

    impl Layout {
        pub fn from_size_align(size: usize, align: usize) -> Result<Layout, LayoutError> {
            if !align.is_power_of_two() || align > 1 << 63 || size > (1 << 63) - align { Err(LayoutError) }
            else { Ok(unsafe { Layout::from_size_align_unchecked(size, align) }) }
        }
        pub fn array<T>(n: usize) -> Result<Layout, LayoutError> {
            let size: usize = ::std::mem::size_of::<T>();
            if size != 0 && n > ((1 << 63) - ::std::mem::align_of::<T>()) / size { Err(LayoutError) }
            else { Ok(::std::intrinsics::layout_of_array::<T>(n)) }
        }
        pub fn for_value<T: ?Sized>(t: &T) -> Layout {
            unsafe { Layout::from_size_align_unchecked(::std::mem::size_of_val(t), ::std::mem::align_of_val(t)) }
        }
        pub fn pad_to_align(&self) -> Layout {
            unsafe { Layout::from_size_align_unchecked(self.size().next_multiple_of(self.align()), self.align()) }
        }
        pub fn extend(&self, next: Layout) -> Result<(Layout, usize), LayoutError> {
            let align: usize = self.align().max(next.align());
            let offset: usize = self.size().next_multiple_of(next.align());
            match Layout::from_size_align(offset + next.size(), align) {
                Ok(layout) => Ok((layout, offset)),
                Err(e) => Err(e),
            }
        }
    }

    pub fn handle_alloc_error(layout: Layout) -> ! { panic!("memory allocation failed") }
}

mod panic {
    pub fn catch_unwind<F: FnOnce() -> T, T>(f: F) -> Result<T, ()> {
        let mut v: ::std::mem::MaybeUninit<T> = ::std::mem::MaybeUninit::uninit();
        if ::std::intrinsics::catch_unwind(f, &mut v) { Ok(unsafe { v.assume_init() }) } else { Err(()) }
    }
}

mod cell {
    pub struct BorrowError;
    pub struct BorrowMutError;

    impl<T: ?Sized> RefCell<T> {
        pub fn try_borrow(&self) -> Result<Ref<T>, BorrowError> {
            if ::std::intrinsics::ref_cell_state(self) < 0 { Err(BorrowError) } else { Ok(self.borrow()) }
        }
        pub fn try_borrow_mut(&self) -> Result<RefMut<T>, BorrowMutError> {
            if ::std::intrinsics::ref_cell_state(self) != 0 { Err(BorrowMutError) } else { Ok(self.borrow_mut()) }
        }
    }
    impl<T> RefCell<T> {
        pub fn replace(&self, t: T) -> T { ::std::mem::replace(&mut *self.borrow_mut(), t) }
        pub fn swap(&self, other: &RefCell<T>) { ::std::mem::swap(&mut *self.borrow_mut(), &mut *other.borrow_mut()); }
        pub fn replace_with<F: FnOnce(&mut T) -> T>(&self, f: F) -> T {
            let mut guard: RefMut<T> = self.borrow_mut();
            let place: &mut T = &mut *guard;
            let replacement: T = f(place);
            ::std::mem::replace(place, replacement)
        }
    }
    impl<T: Default> RefCell<T> {
        pub fn take(&self) -> T { self.replace(<T as Default>::default()) }
    }
    impl<'b, T: ?Sized> Ref<'b, T> {
        pub fn clone(orig: &Ref<'b, T>) -> Ref<'b, T> {
            let (value, count): (*mut T, *mut isize) = ::std::intrinsics::ref_parts(orig);
            unsafe { *count += 1; }
            ::std::intrinsics::ref_from_parts(value as *const T, count)
        }
        pub fn map<U: ?Sized, F: FnOnce(&T) -> &U>(orig: Ref<'b, T>, f: F) -> Ref<'b, U> {
            let value: *const U = f(&*orig) as *const U;
            let (_, count): (*mut T, *mut isize) = ::std::intrinsics::ref_parts(&orig);
            ::std::mem::forget(orig);
            ::std::intrinsics::ref_from_parts(value, count)
        }
        pub fn filter_map<U: ?Sized, F: FnOnce(&T) -> Option<&U>>(orig: Ref<'b, T>, f: F) -> Result<Ref<'b, U>, Ref<'b, T>> {
            let value: *const U = match f(&*orig) { Some(value) => value as *const U, None => { return Err(orig); } };
            Ok(Ref::map(orig, |_| unsafe { &*value }))
        }
        pub fn map_split<U: ?Sized, V: ?Sized, F: FnOnce(&T) -> (&U, &V)>(orig: Ref<'b, T>, f: F) -> (Ref<'b, U>, Ref<'b, V>) {
            let (a, b): (&U, &V) = f(&*orig);
            let (a, b): (*const U, *const V) = (a as *const U, b as *const V);
            let other: Ref<'b, T> = Ref::clone(&orig);
            (Ref::map(other, |_| unsafe { &*a }), Ref::map(orig, |_| unsafe { &*b }))
        }
    }
    impl<'b, T: ?Sized> RefMut<'b, T> {
        pub fn map<U: ?Sized, F: FnOnce(&mut T) -> &mut U>(mut orig: RefMut<'b, T>, f: F) -> RefMut<'b, U> {
            let value: *mut U = f(&mut *orig) as *mut U;
            let (_, count): (*mut T, *mut isize) = ::std::intrinsics::ref_mut_parts(&orig);
            ::std::mem::forget(orig);
            ::std::intrinsics::ref_mut_from_parts(value, count)
        }
        pub fn filter_map<U: ?Sized, F: FnOnce(&mut T) -> Option<&mut U>>(mut orig: RefMut<'b, T>, f: F)
            -> Result<RefMut<'b, U>, RefMut<'b, T>> {
            let value: *mut U = match f(&mut *orig) { Some(value) => value as *mut U, None => { return Err(orig); } };
            let (_, count): (*mut T, *mut isize) = ::std::intrinsics::ref_mut_parts(&orig);
            ::std::mem::forget(orig);
            Ok(::std::intrinsics::ref_mut_from_parts(value, count))
        }
        pub fn map_split<U: ?Sized, V: ?Sized, F: FnOnce(&mut T) -> (&mut U, &mut V)>(mut orig: RefMut<'b, T>, f: F)
            -> (RefMut<'b, U>, RefMut<'b, V>) {
            let (a, b): (&mut U, &mut V) = f(&mut *orig);
            let (a, b): (*mut U, *mut V) = (a as *mut U, b as *mut V);
            let (_, count): (*mut T, *mut isize) = ::std::intrinsics::ref_mut_parts(&orig);
            unsafe { *count -= 1; }
            ::std::mem::forget(orig);
            (::std::intrinsics::ref_mut_from_parts(a, count), ::std::intrinsics::ref_mut_from_parts(b, count))
        }
    }
    impl<T: ?Sized> Cell<T> {
        pub fn from_mut(t: &mut T) -> &Cell<T> { unsafe { &*(t as *mut T as *const Cell<T>) } }
    }
    impl<T: ?Sized> UnsafeCell<T> {
        pub fn from_mut(value: &mut T) -> &mut UnsafeCell<T> { unsafe { &mut *(value as *mut T as *mut UnsafeCell<T>) } }
        pub fn raw_get(this: *const UnsafeCell<T>) -> *mut T { this as *const T as *mut T }
    }
    impl<T: Default> Cell<T> {
        pub fn take(&self) -> T { self.replace(<T as Default>::default()) }
    }
    impl<T: Copy> Cell<T> {
        pub fn update<F: FnOnce(T) -> T>(&self, f: F) { self.set(f(self.get())); }
    }
    impl<T> Cell<[T]> {
        pub fn as_slice_of_cells(&self) -> &[Cell<T>] { unsafe { &*(self as *const Cell<[T]> as *const [Cell<T>]) } }
    }
    impl<T, const N: usize> Cell<[T; N]> {
        pub fn as_array_of_cells(&self) -> &[Cell<T>; N] { unsafe { &*(self as *const Cell<[T; N]> as *const [Cell<T>; N]) } }
    }

    pub fn unsize<T, const N: usize>(cell: &Cell<[T; N]>) -> &Cell<[T]> {
        unsafe { &*(cell as *const Cell<[T; N]> as *const [T; N] as *const [T] as *const Cell<[T]>) }
    }

    pub struct OnceCell<T> { inner: UnsafeCell<Option<T>> }

    impl<T> OnceCell<T> {
        pub fn new() -> OnceCell<T> { OnceCell { inner: UnsafeCell::new(None) } }
        pub fn from_value(value: T) -> OnceCell<T> { OnceCell { inner: UnsafeCell::new(Some(value)) } }
        pub fn get(&self) -> Option<&T> { unsafe { (*self.inner.get()).as_ref() } }
        pub fn get_mut(&mut self) -> Option<&mut T> { self.inner.get_mut().as_mut() }
        pub fn set(&self, value: T) -> Result<(), T> {
            if self.get().is_some() { return Err(value); }
            unsafe { *self.inner.get() = Some(value); }
            Ok(())
        }
        pub fn get_or_init<F: FnOnce() -> T>(&self, f: F) -> &T {
            if self.get().is_none() {
                let value: T = f();
                if self.set(value).is_err() { panic!("reentrant init"); }
            }
            self.get().unwrap()
        }
        pub fn into_inner(self) -> Option<T> { self.inner.into_inner() }
        pub fn take(&mut self) -> Option<T> { ::std::mem::take(self).into_inner() }
    }
    impl<T> Default for OnceCell<T> { fn default() -> OnceCell<T> { OnceCell::new() } }
}

mod rc {
    impl<T: ?Sized> Rc<T> {
        pub fn get_mut(this: &mut Rc<T>) -> Option<&mut T> {
            if Rc::strong_count(this) == 1 && Rc::weak_count(this) == 0 {
                Some(unsafe { ::std::intrinsics::rc_get_mut(this) })
            } else {
                None
            }
        }
        pub unsafe fn increment_strong_count(ptr: *const T) {
            unsafe {
                let rc: Rc<T> = Rc::from_raw(ptr);
                ::std::mem::forget(Rc::clone(&rc));
                ::std::mem::forget(rc);
            }
        }
        pub unsafe fn decrement_strong_count(ptr: *const T) { unsafe { drop(Rc::from_raw(ptr)); } }
    }
    impl<T> Rc<T> {
        pub fn try_unwrap(this: Rc<T>) -> Result<T, Rc<T>> {
            if Rc::strong_count(&this) != 1 { return Err(this); }
            unsafe {
                let value: T = ::std::ptr::read(Rc::as_ptr(&this));
                ::std::intrinsics::rc_leave(this);
                Ok(value)
            }
        }
        pub fn into_inner(this: Rc<T>) -> Option<T> { Rc::try_unwrap(this).ok() }
        pub fn pin(value: T) -> ::std::pin::Pin<Rc<T>> { unsafe { ::std::pin::Pin::new_unchecked(Rc::new(value)) } }
        pub fn new_uninit() -> Rc<::std::mem::MaybeUninit<T>> { Rc::new(::std::mem::MaybeUninit::uninit()) }
        pub fn new_zeroed() -> Rc<::std::mem::MaybeUninit<T>> {
            let mut rc: Rc<::std::mem::MaybeUninit<T>> = Rc::new_uninit();
            unsafe { ::std::ptr::write_bytes(::std::intrinsics::rc_get_mut(&mut rc), 0, 1); }
            rc
        }
    }
    impl<T> Rc<[T]> {
        pub fn new_uninit_slice(len: usize) -> Rc<[::std::mem::MaybeUninit<T>]> {
            ::std::convert::rc_box(<Box<[T]>>::new_uninit_slice(len))
        }
        pub fn new_zeroed_slice(len: usize) -> Rc<[::std::mem::MaybeUninit<T>]> {
            ::std::convert::rc_box(<Box<[T]>>::new_zeroed_slice(len))
        }
    }
    impl<T> Rc<::std::mem::MaybeUninit<T>> {
        pub unsafe fn assume_init(self) -> Rc<T> { unsafe { Rc::from_raw(Rc::into_raw(self) as *const T) } }
    }
    impl<T> Rc<[::std::mem::MaybeUninit<T>]> {
        pub unsafe fn assume_init__2(self) -> Rc<[T]> { unsafe { Rc::from_raw(Rc::into_raw(self) as *const [T]) } }
    }
    impl<T: Clone> Rc<T> {
        pub fn make_mut(this: &mut Rc<T>) -> &mut T {
            if Rc::strong_count(this) != 1 {
                let copy: Rc<T> = if ::std::intrinsics::is_copy::<T>() {
                    unsafe { ::std::intrinsics::rc_copy(this) }
                } else {
                    Rc::new((**this).clone())
                };
                *this = copy;
            } else if Rc::weak_count(this) != 0 {
                unsafe {
                    let copy: Rc<T> = ::std::intrinsics::rc_copy(this);
                    ::std::intrinsics::rc_leave(::std::mem::replace(this, copy));
                }
            }
            unsafe { ::std::intrinsics::rc_get_mut(this) }
        }
    }
    impl<T: Clone> Rc<T> {
        pub fn unwrap_or_clone(this: Rc<T>) -> T { match Rc::try_unwrap(this) { Ok(value) => value, Err(rc) => (*rc).clone() } }
    }
    impl<T: ?Sized> Weak<T> {
        pub fn upgrade(&self) -> Option<Rc<T>> {
            if self.strong_count() == 0 { None } else { Some(unsafe { ::std::intrinsics::weak_upgrade(self) }) }
        }
        pub fn weak_count(&self) -> usize { match self.upgrade() { Some(rc) => Rc::weak_count(&rc), None => 0 } }
        pub fn into_raw(self) -> *const T {
            let ptr: *const T = self.as_ptr();
            ::std::mem::forget(self);
            ptr
        }
        pub fn ptr_eq(&self, other: &Weak<T>) -> bool { self.as_ptr() == other.as_ptr() }
    }
}

mod num {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct TryFromIntError(());

    // The number as a pointer, so that zero is not a value.
    #[derive(Clone, Copy, PartialEq, Eq)]
    pub struct NonZeroUsize { ptr: ::std::ptr::NonNull<u8> }

    impl NonZeroUsize {
        pub fn new(n: usize) -> Option<NonZeroUsize> {
            if n == 0 { None } else { Some(unsafe { NonZeroUsize::new_unchecked(n) }) }
        }
        pub unsafe fn new_unchecked(n: usize) -> NonZeroUsize {
            unsafe { NonZeroUsize { ptr: ::std::ptr::NonNull::new_unchecked(::std::ptr::without_provenance_mut(n)) } }
        }
        pub fn get(self) -> usize { self.ptr.as_ptr().addr() }
    }
    impl PartialOrd for NonZeroUsize {
        fn partial_cmp(&self, other: &NonZeroUsize) -> Option<::std::cmp::Ordering> { self.get().partial_cmp(&other.get()) }
    }
    impl Ord for NonZeroUsize {
        fn cmp(&self, other: &NonZeroUsize) -> ::std::cmp::Ordering { self.get().cmp(&other.get()) }
    }
}

mod ptr {
    pub fn from_ref<T: ?Sized>(r: &T) -> *const T { r }
    pub fn from_mut<T: ?Sized>(r: &mut T) -> *mut T { r }
    pub fn dangling<T>() -> *const T { ::std::ptr::without_provenance(::std::mem::align_of::<T>()) }
    pub fn dangling_mut<T>() -> *mut T { ::std::ptr::without_provenance_mut(::std::mem::align_of::<T>()) }
    pub fn with_exposed_provenance<T>(addr: usize) -> *const T { addr as *const T }
    pub fn with_exposed_provenance_mut<T>(addr: usize) -> *mut T { addr as *mut T }
    pub fn without_provenance_mut<T>(addr: usize) -> *mut T { ::std::ptr::without_provenance::<T>(addr) as *mut T }
    pub fn slice_from_raw_parts_mut<T>(data: *mut T, len: usize) -> *mut [T] {
        ::std::ptr::slice_from_raw_parts(data as *const T, len) as *mut [T]
    }
    pub fn addr_eq<T: ?Sized, U: ?Sized>(p: *const T, q: *const U) -> bool { p as *const () == q as *const () }
    pub fn fn_addr_eq<T, U>(f: T, g: U) -> bool {
        let (f, g): (fn(), fn()) = unsafe { (::std::mem::transmute_copy::<T, fn()>(&f), ::std::mem::transmute_copy::<U, fn()>(&g)) };
        f as *const () == g as *const ()
    }

    impl<T: ?Sized> NonNull<T> {
        pub fn new(ptr: *mut T) -> Option<NonNull<T>> {
            if ptr.is_null() { None } else { Some(unsafe { NonNull::new_unchecked(ptr) }) }
        }
        pub fn from_mut(r: &mut T) -> NonNull<T> { NonNull::from(r) }
        pub fn addr(self) -> ::std::num::NonZeroUsize {
            unsafe { ::std::num::NonZeroUsize::new_unchecked(self.as_ptr().addr()) }
        }
        pub fn cast<U>(self) -> NonNull<U> { unsafe { NonNull::new_unchecked(self.as_ptr() as *mut U) } }
        pub unsafe fn drop_in_place(self) { unsafe { self.as_ptr().drop_in_place() } }
    }
    impl<T> NonNull<T> {
        pub unsafe fn add(self, count: usize) -> NonNull<T> { unsafe { NonNull::new_unchecked(self.as_ptr().add(count)) } }
        pub unsafe fn sub(self, count: usize) -> NonNull<T> { unsafe { NonNull::new_unchecked(self.as_ptr().sub(count)) } }
        pub unsafe fn offset(self, count: isize) -> NonNull<T> {
            unsafe { NonNull::new_unchecked(self.as_ptr().offset(count)) }
        }
        pub unsafe fn offset_from(self, origin: NonNull<T>) -> isize { unsafe { self.as_ptr().offset_from(origin.as_ptr()) } }
        pub unsafe fn read(self) -> T { unsafe { self.as_ptr().read() } }
        pub unsafe fn read_unaligned(self) -> T { unsafe { self.as_ptr().read_unaligned() } }
        pub unsafe fn write(self, val: T) { unsafe { self.as_ptr().write(val) } }
        pub unsafe fn write_unaligned(self, val: T) { unsafe { self.as_ptr().write_unaligned(val) } }
        pub unsafe fn write_bytes(self, val: u8, count: usize) { unsafe { self.as_ptr().write_bytes(val, count) } }
        pub unsafe fn replace(self, src: T) -> T { unsafe { self.as_ptr().replace(src) } }
        pub unsafe fn swap(self, with: NonNull<T>) { unsafe { self.as_ptr().swap(with.as_ptr()) } }
        pub unsafe fn copy_to(self, dest: NonNull<T>, count: usize) { unsafe { self.as_ptr().copy_to(dest.as_ptr(), count) } }
        pub unsafe fn copy_from(self, src: NonNull<T>, count: usize) { unsafe { self.as_ptr().copy_from(src.as_ptr(), count) } }
        pub unsafe fn copy_to_nonoverlapping(self, dest: NonNull<T>, count: usize) {
            unsafe { self.as_ptr().copy_to_nonoverlapping(dest.as_ptr(), count) }
        }
        pub unsafe fn copy_from_nonoverlapping(self, src: NonNull<T>, count: usize) {
            unsafe { self.as_ptr().copy_from_nonoverlapping(src.as_ptr(), count) }
        }
        pub fn is_aligned(self) -> bool { self.as_ptr().is_aligned() }
        pub fn align_offset(self, align: usize) -> usize { self.as_ptr().align_offset(align) }
        pub unsafe fn offset_from_unsigned(self, origin: NonNull<T>) -> usize {
            unsafe { self.as_ptr().offset_from_unsigned(origin.as_ptr() as *const T) }
        }
        pub unsafe fn byte_offset(self, count: isize) -> NonNull<T> { unsafe { NonNull::new_unchecked(self.as_ptr().byte_offset(count)) } }
        pub unsafe fn byte_offset_from<U>(self, origin: NonNull<U>) -> isize {
            unsafe { self.as_ptr().byte_offset_from(origin.as_ptr() as *const U) }
        }
        pub unsafe fn byte_add(self, count: usize) -> NonNull<T> { unsafe { NonNull::new_unchecked(self.as_ptr().byte_add(count)) } }
        pub unsafe fn byte_sub(self, count: usize) -> NonNull<T> { unsafe { NonNull::new_unchecked(self.as_ptr().byte_sub(count)) } }
        pub unsafe fn read_volatile(self) -> T { unsafe { self.as_ptr().read_volatile() } }
        pub unsafe fn write_volatile(self, val: T) { unsafe { self.as_ptr().write_volatile(val) } }
    }
    impl<T> NonNull<[T]> {
        pub fn slice_from_raw_parts(data: NonNull<T>, len: usize) -> NonNull<[T]> {
            unsafe { NonNull::new_unchecked(::std::ptr::slice_from_raw_parts_mut(data.as_ptr(), len)) }
        }
        pub fn len(self) -> usize { self.as_ptr().len() }
        pub fn is_empty(self) -> bool { self.len() == 0 }
    }
}

mod const_ptr {
    impl<T> *const T {
        pub fn is_aligned(self) -> bool { self.addr() % ::std::mem::align_of::<T>() == 0 }
        pub fn align_offset(self, align: usize) -> usize {
            if !align.is_power_of_two() { panic!("align_offset: align is not a power-of-two"); }
            let mut n: usize = 0;
            while n < align {
                if self.wrapping_add(n).addr() % align == 0 { return n; }
                n += 1;
            }
            usize::MAX
        }
        pub fn map_addr<F: FnOnce(usize) -> usize>(self, f: F) -> *const T { self.with_addr(f(self.addr())) }
        pub unsafe fn byte_add(self, count: usize) -> *const T { unsafe { (self as *const u8).add(count) as *const T } }
        pub unsafe fn byte_sub(self, count: usize) -> *const T { unsafe { (self as *const u8).sub(count) as *const T } }
        pub unsafe fn byte_offset(self, count: isize) -> *const T { unsafe { (self as *const u8).offset(count) as *const T } }
        pub fn wrapping_byte_add(self, count: usize) -> *const T { (self as *const u8).wrapping_add(count) as *const T }
        pub fn wrapping_byte_sub(self, count: usize) -> *const T { (self as *const u8).wrapping_sub(count) as *const T }
        pub fn wrapping_byte_offset(self, count: isize) -> *const T { (self as *const u8).wrapping_offset(count) as *const T }
        pub unsafe fn byte_offset_from<U>(self, origin: *const U) -> isize {
            unsafe { (self as *const u8).offset_from(origin as *const u8) }
        }
        pub unsafe fn offset_from_unsigned(self, origin: *const T) -> usize {
            let d = unsafe { self.offset_from(origin) };
            if d < 0 { unsafe { ::std::hint::unreachable_unchecked() } }
            d as usize
        }
        pub unsafe fn byte_offset_from_unsigned<U>(self, origin: *const U) -> usize {
            unsafe { (self as *const u8).offset_from_unsigned(origin as *const u8) }
        }
    }
    impl<T> *const [T] {
        pub fn is_empty(self) -> bool { self.len() == 0 }
    }
    impl<T: ?Sized> *const T {
        pub unsafe fn as_ref<'a>(self) -> Option<&'a T> {
            if self.is_null() { None } else { Some(unsafe { &*self }) }
        }
    }
}

mod mut_ptr {
    impl<T> *mut T {
        pub fn is_aligned(self) -> bool { self.addr() % ::std::mem::align_of::<T>() == 0 }
        pub fn align_offset(self, align: usize) -> usize {
            if !align.is_power_of_two() { panic!("align_offset: align is not a power-of-two"); }
            let mut n: usize = 0;
            while n < align {
                if self.wrapping_add(n).addr() % align == 0 { return n; }
                n += 1;
            }
            usize::MAX
        }
        pub fn map_addr<F: FnOnce(usize) -> usize>(self, f: F) -> *mut T { self.with_addr(f(self.addr())) }
        pub unsafe fn byte_add(self, count: usize) -> *mut T { unsafe { (self as *mut u8).add(count) as *mut T } }
        pub unsafe fn byte_sub(self, count: usize) -> *mut T { unsafe { (self as *mut u8).sub(count) as *mut T } }
        pub unsafe fn byte_offset(self, count: isize) -> *mut T { unsafe { (self as *mut u8).offset(count) as *mut T } }
        pub fn wrapping_byte_add(self, count: usize) -> *mut T { (self as *mut u8).wrapping_add(count) as *mut T }
        pub fn wrapping_byte_sub(self, count: usize) -> *mut T { (self as *mut u8).wrapping_sub(count) as *mut T }
        pub fn wrapping_byte_offset(self, count: isize) -> *mut T { (self as *mut u8).wrapping_offset(count) as *mut T }
        pub unsafe fn byte_offset_from<U>(self, origin: *const U) -> isize {
            unsafe { (self as *mut u8).offset_from(origin as *const u8) }
        }
        pub unsafe fn offset_from_unsigned(self, origin: *const T) -> usize {
            let d = unsafe { self.offset_from(origin) };
            if d < 0 { unsafe { ::std::hint::unreachable_unchecked() } }
            d as usize
        }
        pub unsafe fn byte_offset_from_unsigned<U>(self, origin: *mut U) -> usize {
            unsafe { (self as *const u8).offset_from_unsigned(origin as *const u8) }
        }
        pub unsafe fn copy_from(self, src: *const T, count: usize) { unsafe { ::std::ptr::copy(src, self, count) } }
        pub unsafe fn copy_from_nonoverlapping(self, src: *const T, count: usize) {
            unsafe { ::std::ptr::copy_nonoverlapping(src, self, count) }
        }
    }
    impl<T> *mut [T] {
        pub fn is_empty(self) -> bool { self.len() == 0 }
    }
    impl<T: ?Sized> *mut T {
        pub unsafe fn as_ref<'a>(self) -> Option<&'a T> {
            if self.is_null() { None } else { Some(unsafe { &*self }) }
        }
        pub unsafe fn as_mut<'a>(self) -> Option<&'a mut T> {
            if self.is_null() { None } else { Some(unsafe { &mut *self }) }
        }
    }
}

mod char {
    impl char {
        pub fn len_utf8(self) -> usize {
            let c: u32 = self as u32;
            if c < 0x80 { 1 } else if c < 0x800 { 2 } else if c < 0x10000 { 3 } else { 4 }
        }
        pub fn is_ascii(&self) -> bool { (*self as u32) < 0x80 }
    }
    pub fn from_u32(i: u32) -> Option<char> {
        if i >= 0x110000 || (i >= 0xd800 && i < 0xe000) { None } else { Some(unsafe { ::std::char::from_u32_unchecked(i) }) }
    }
    pub unsafe fn from_u32_unchecked(i: u32) -> char { unsafe { ::std::mem::transmute::<u32, char>(i) } }
}

mod str {
    pub unsafe fn from_utf8_unchecked(v: &[u8]) -> &str { unsafe { ::std::mem::transmute::<&[u8], &str>(v) } }
    pub unsafe fn from_utf8_unchecked_mut(v: &mut [u8]) -> &mut str { unsafe { &mut *(v as *mut [u8] as *mut str) } }

    // `error_len` is 0 if the text ends too early.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Utf8Error { valid_up_to: usize, error_len: usize }
    impl Utf8Error {
        pub fn valid_up_to(&self) -> usize { self.valid_up_to }
        pub fn error_len(&self) -> Option<usize> { if self.error_len == 0 { None } else { Some(self.error_len) } }
    }

    // How many bytes a character has that begins with `b`, and the bounds of the second byte.
    pub fn utf8_width(b: u8) -> (usize, u8, u8) {
        if b < 0x80 { (1, 0, 0) }
        else if b < 0xc2 { (0, 0, 0) }
        else if b < 0xe0 { (2, 0x80, 0xbf) }
        else if b < 0xf0 { (3, if b == 0xe0 { 0xa0 } else { 0x80 }, if b == 0xed { 0x9f } else { 0xbf }) }
        else if b < 0xf5 { (4, if b == 0xf0 { 0x90 } else { 0x80 }, if b == 0xf4 { 0x8f } else { 0xbf }) }
        else { (0, 0, 0) }
    }
    pub fn check_utf8(v: &[u8]) -> Result<(), Utf8Error> {
        let mut i: usize = 0;
        while i < v.len() {
            let (width, low, high): (usize, u8, u8) = ::std::str::utf8_width(v[i]);
            if width == 0 { return Err(Utf8Error { valid_up_to: i, error_len: 1 }); }
            let mut k: usize = 1;
            while k < width {
                if i + k >= v.len() { return Err(Utf8Error { valid_up_to: i, error_len: 0 }); }
                let b: u8 = v[i + k];
                let (low, high): (u8, u8) = if k == 1 { (low, high) } else { (0x80, 0xbf) };
                if b < low || high < b { return Err(Utf8Error { valid_up_to: i, error_len: k }); }
                k += 1;
            }
            i += width;
        }
        Ok(())
    }
    pub fn from_utf8(v: &[u8]) -> Result<&str, Utf8Error> {
        match ::std::str::check_utf8(v) { Ok(()) => Ok(unsafe { ::std::str::from_utf8_unchecked(v) }), Err(e) => Err(e) }
    }
    pub fn from_utf8_mut(v: &mut [u8]) -> Result<&mut str, Utf8Error> {
        match ::std::str::check_utf8(v) { Ok(()) => Ok(unsafe { ::std::str::from_utf8_unchecked_mut(v) }), Err(e) => Err(e) }
    }

    // The character at the start of the text that `iter` still has.
    pub struct Chars<'a> { iter: ::std::slice::Iter<'a, u8> }
    impl<'a> Iterator for Chars<'a> {
        type Item = char;
        fn next(&mut self) -> Option<char> {
            let first: u8 = match self.iter.next() { Some(b) => *b, None => { return None; } };
            let (width, _, _): (usize, u8, u8) = ::std::str::utf8_width(first);
            if width < 2 { return Some(first as char); }
            let mut c: u32 = first as u32 & (0x7f >> width);
            let mut k: usize = 1;
            while k < width {
                c = c << 6 | (match self.iter.next() { Some(b) => *b, None => 0 }) as u32 & 0x3f;
                k += 1;
            }
            Some(unsafe { ::std::char::from_u32_unchecked(c) })
        }
        fn next_back(&mut self) -> Option<char> {
            let mut c: u32 = 0;
            let mut shift: u32 = 0;
            while let Some(b) = self.iter.next_back() {
                if *b < 0x80 { return Some(*b as char); }
                if *b < 0xc0 { c = c | (*b as u32 & 0x3f) << shift; shift += 6; }
                else {
                    let (width, _, _): (usize, u8, u8) = ::std::str::utf8_width(*b);
                    return Some(unsafe { ::std::char::from_u32_unchecked(c | (*b as u32 & (0x7f >> width)) << shift) });
                }
            }
            None
        }
        fn size_hint(&self) -> (usize, Option<usize>) { let n: usize = self.iter.len(); ((n + 3) / 4, Some(n)) }
    }
    impl<'a> Chars<'a> {
        pub fn as_str(&self) -> &'a str { unsafe { ::std::str::from_utf8_unchecked(self.iter.as_slice()) } }
    }
    pub struct CharIndices<'a> { front: usize, iter: Chars<'a> }
    impl<'a> Iterator for CharIndices<'a> {
        type Item = (usize, char);
        fn next(&mut self) -> Option<(usize, char)> {
            let before: usize = self.iter.iter.len();
            match self.iter.next() {
                Some(c) => {
                    let i: usize = self.front;
                    self.front += before - self.iter.iter.len();
                    Some((i, c))
                }
                None => None,
            }
        }
        fn next_back(&mut self) -> Option<(usize, char)> {
            match self.iter.next_back() { Some(c) => Some((self.front + self.iter.iter.len(), c)), None => None }
        }
        fn size_hint(&self) -> (usize, Option<usize>) { self.iter.size_hint() }
    }

    impl str {
        pub fn len(&self) -> usize { self.as_bytes().len() }
        pub fn is_empty(&self) -> bool { self.len() == 0 }
        pub fn as_bytes(&self) -> &[u8] { unsafe { ::std::mem::transmute::<&str, &[u8]>(self) } }
        pub fn as_ptr(&self) -> *const u8 { self.as_bytes().as_ptr() }
        pub unsafe fn as_bytes_mut(&mut self) -> &mut [u8] { unsafe { &mut *(self as *mut str as *mut [u8]) } }
        pub fn as_mut_ptr(&mut self) -> *mut u8 { self as *mut str as *mut u8 }
        pub fn is_char_boundary(&self, index: usize) -> bool {
            if index == 0 || index == self.len() { true } else if index > self.len() { false }
            else { let b: u8 = self.as_bytes()[index]; b < 0x80 || b >= 0xc0 }
        }
        pub fn split_at_checked(&self, mid: usize) -> Option<(&str, &str)> {
            if !self.is_char_boundary(mid) { return None; }
            let (a, b): (&[u8], &[u8]) = self.as_bytes().split_at(mid);
            Some(unsafe { (::std::str::from_utf8_unchecked(a), ::std::str::from_utf8_unchecked(b)) })
        }
        pub fn split_at(&self, mid: usize) -> (&str, &str) {
            match self.split_at_checked(mid) { Some(pair) => pair, None => panic!("failed to slice string") }
        }
        pub fn split_at_mut_checked(&mut self, mid: usize) -> Option<(&mut str, &mut str)> {
            if !self.is_char_boundary(mid) { return None; }
            unsafe {
                let (a, b): (&mut [u8], &mut [u8]) = self.as_bytes_mut().split_at_mut(mid);
                Some((::std::str::from_utf8_unchecked_mut(a), ::std::str::from_utf8_unchecked_mut(b)))
            }
        }
        pub fn split_at_mut(&mut self, mid: usize) -> (&mut str, &mut str) {
            match self.split_at_mut_checked(mid) { Some(pair) => pair, None => panic!("failed to slice string") }
        }
        pub fn chars(&self) -> Chars<'_> { Chars { iter: self.as_bytes().iter() } }
        pub fn char_indices(&self) -> CharIndices<'_> { CharIndices { front: 0, iter: self.chars() } }
        pub fn is_ascii(&self) -> bool { self.as_bytes().iter().all(|b: &u8| *b < 0x80) }
        pub fn make_ascii_uppercase(&mut self) {
            for b in unsafe { self.as_bytes_mut() } { if *b >= 0x61 && *b <= 0x7a { *b -= 0x20; } }
        }
        pub fn make_ascii_lowercase(&mut self) {
            for b in unsafe { self.as_bytes_mut() } { if *b >= 0x41 && *b <= 0x5a { *b += 0x20; } }
        }
        pub fn to_string(&self) -> String { String::from(self) }
        pub fn to_owned(&self) -> String { String::from(self) }
        pub fn into_boxed_bytes(self: Box<str>) -> Box<[u8]> { unsafe { ::std::mem::transmute::<Box<str>, Box<[u8]>>(self) } }
        pub fn into_string(self: Box<str>) -> String { unsafe { String::from_utf8_unchecked(self.into_boxed_bytes().into_vec()) } }
    }
}

mod string {
    // The bytes in UTF-8.
    #[derive(Clone)]
    pub struct String { vec: Vec<u8> }

    impl String {
        pub fn new() -> String { String { vec: Vec::new() } }
        pub fn with_capacity(capacity: usize) -> String { String { vec: Vec::with_capacity(capacity) } }
        pub fn from(s: &str) -> String { ::std::convert::string_str(s) }
        pub unsafe fn from_raw_parts(buf: *mut u8, length: usize, capacity: usize) -> String {
            unsafe { String { vec: Vec::from_raw_parts(buf, length, capacity) } }
        }
        pub unsafe fn as_mut_vec(&mut self) -> &mut Vec<u8> { &mut self.vec }
        pub fn as_mut_ptr(&mut self) -> *mut u8 { self.vec.as_mut_ptr() }
        pub fn push_str(&mut self, string: &str) {
            self.vec.extend_from_slice(string.as_bytes());
        }
        pub fn push(&mut self, ch: char) {
            let c: u32 = ch as u32;
            if c < 0x80 { self.vec.push(c as u8); return; }
            if c < 0x800 { self.vec.push((0xc0 + c / 0x40) as u8); }
            else {
                if c < 0x10000 { self.vec.push((0xe0 + c / 0x1000) as u8); }
                else {
                    self.vec.push((0xf0 + c / 0x40000) as u8);
                    self.vec.push((0x80 + c / 0x1000 % 0x40) as u8);
                }
                self.vec.push((0x80 + c / 0x40 % 0x40) as u8);
            }
            self.vec.push((0x80 + c % 0x40) as u8);
        }
        pub fn len(&self) -> usize { self.vec.len() }
        pub fn capacity(&self) -> usize { self.vec.capacity() }
        pub fn is_empty(&self) -> bool { self.vec.is_empty() }
        pub fn clear(&mut self) { self.vec.clear(); }
        pub fn as_str(&self) -> &str { unsafe { ::std::mem::transmute::<&[u8], &str>(self.vec.as_slice()) } }
        pub fn into_bytes(self) -> Vec<u8> { self.vec }
        pub fn into_boxed_str(self) -> Box<str> {
            unsafe { ::std::mem::transmute::<Box<[u8]>, Box<str>>(self.vec.into_boxed_slice()) }
        }
        pub unsafe fn from_utf8_unchecked(bytes: Vec<u8>) -> String { String { vec: bytes } }
        pub fn from_utf8(vec: Vec<u8>) -> Result<String, FromUtf8Error> {
            match ::std::str::check_utf8(vec.as_slice()) {
                Ok(()) => Ok(String { vec }),
                Err(error) => Err(FromUtf8Error { bytes: vec, error }),
            }
        }
        pub fn into_raw_parts(self) -> (*mut u8, usize, usize) { self.vec.into_raw_parts() }
        pub fn as_mut_str(&mut self) -> &mut str { unsafe { ::std::str::from_utf8_unchecked_mut(self.vec.as_mut_slice()) } }
        pub fn reserve(&mut self, additional: usize) { self.vec.reserve(additional); }
        pub fn shrink_to_fit(&mut self) { self.vec.shrink_to_fit(); }
        pub fn leak<'a>(self) -> &'a mut str { unsafe { ::std::str::from_utf8_unchecked_mut(self.vec.leak()) } }
        pub fn truncate(&mut self, new_len: usize) {
            if new_len <= self.len() {
                assert!(self.is_char_boundary(new_len));
                self.vec.truncate(new_len);
            }
        }
        pub fn pop(&mut self) -> Option<char> {
            let ch: char = match self.as_str().chars().next_back() { Some(ch) => ch, None => { return None; } };
            let newlen: usize = self.len() - ch.len_utf8();
            unsafe { self.vec.set_len(newlen); }
            Some(ch)
        }
        pub fn remove(&mut self, idx: usize) -> char {
            let ch: char = match self.as_str().split_at(idx).1.chars().next() {
                Some(ch) => ch,
                None => panic!("cannot remove a char from the end of a string"),
            };
            let next: usize = idx + ch.len_utf8();
            let len: usize = self.len();
            unsafe {
                let from: *const u8 = self.vec.as_ptr().add(next);
                ::std::ptr::copy(from, self.vec.as_mut_ptr().add(idx), len - next);
                self.vec.set_len(len - (next - idx));
            }
            ch
        }
        pub fn insert(&mut self, idx: usize, ch: char) {
            let mut text: String = String::new();
            text.push(ch);
            self.insert_str(idx, text.as_str());
        }
        pub fn insert_str(&mut self, idx: usize, string: &str) {
            assert!(self.is_char_boundary(idx));
            let (len, amt): (usize, usize) = (self.len(), string.len());
            self.vec.reserve(amt);
            unsafe {
                let from: *const u8 = self.vec.as_ptr().add(idx);
                ::std::ptr::copy(from, self.vec.as_mut_ptr().add(idx + amt), len - idx);
                ::std::ptr::copy_nonoverlapping(string.as_ptr(), self.vec.as_mut_ptr().add(idx), amt);
                self.vec.set_len(len + amt);
            }
        }
        pub fn split_off(&mut self, at: usize) -> String {
            assert!(self.is_char_boundary(at));
            String { vec: self.vec.split_off(at) }
        }
    }
    #[derive(PartialEq, Eq, Debug, Clone)]
    pub struct FromUtf8Error { bytes: Vec<u8>, error: ::std::str::Utf8Error }
    impl FromUtf8Error {
        pub fn as_bytes(&self) -> &[u8] { self.bytes.as_slice() }
        pub fn into_bytes(self) -> Vec<u8> { self.bytes }
        pub fn utf8_error(&self) -> ::std::str::Utf8Error { self.error }
    }

    impl ::std::ops::Deref for String {
        type Target = str;
        fn deref(&self) -> &str { self.as_str() }
    }
    impl ::std::ops::DerefMut for String { fn deref_mut(&mut self) -> &mut str { self.as_mut_str() } }
    impl Default for String { fn default() -> String { String::new() } }
}

mod slice {
    pub fn from_ref<T>(s: &T) -> &[T] { unsafe { ::std::slice::from_raw_parts(s, 1) } }
    pub fn from_mut<T>(s: &mut T) -> &mut [T] { unsafe { ::std::slice::from_raw_parts_mut(s, 1) } }

    // The pointer is to the first of `len` elements.
    pub struct Iter<'a, T> { ptr: *const T, len: usize, marker: ::std::marker::PhantomData<&'a T> }
    pub struct IterMut<'a, T> { ptr: *mut T, len: usize, marker: ::std::marker::PhantomData<&'a mut T> }

    impl<'a, T> Iterator for Iter<'a, T> {
        type Item = &'a T;
        fn next(&mut self) -> Option<&'a T> {
            if self.len == 0 { None } else {
                let p: *const T = self.ptr;
                self.len -= 1;
                unsafe {
                    self.ptr = p.add(1);
                    Some(&*p)
                }
            }
        }
        fn next_back(&mut self) -> Option<&'a T> {
            if self.len == 0 { None } else {
                self.len -= 1;
                Some(unsafe { &*self.ptr.add(self.len) })
            }
        }
        fn len(&self) -> usize { self.len }
        fn size_hint(&self) -> (usize, Option<usize>) { (self.len, Some(self.len)) }
        fn trusted_len(&self) -> Option<usize> { Some(self.len) }
    }
    impl<'a, T> Iter<'a, T> {
        pub fn as_slice(&self) -> &'a [T] { unsafe { ::std::slice::from_raw_parts(self.ptr, self.len) } }
    }
    impl<'a, T> IterMut<'a, T> {
        pub fn into_slice(self) -> &'a mut [T] { unsafe { ::std::slice::from_raw_parts_mut(self.ptr, self.len) } }
    }
    impl<'a, T> Iterator for IterMut<'a, T> {
        type Item = &'a mut T;
        fn next(&mut self) -> Option<&'a mut T> {
            if self.len == 0 { None } else {
                let p: *mut T = self.ptr;
                self.len -= 1;
                unsafe {
                    self.ptr = p.add(1);
                    Some(&mut *p)
                }
            }
        }
        fn next_back(&mut self) -> Option<&'a mut T> {
            if self.len == 0 { None } else {
                self.len -= 1;
                Some(unsafe { &mut *self.ptr.add(self.len) })
            }
        }
        fn len(&self) -> usize { self.len }
        fn size_hint(&self) -> (usize, Option<usize>) { (self.len, Some(self.len)) }
        fn trusted_len(&self) -> Option<usize> { Some(self.len) }
    }

    // The start and the end of a range in a slice of length `len`.
    pub trait SliceRange { fn ends_in_slice(self, len: usize) -> (usize, usize); }
    impl SliceRange for ::std::ops::Range<usize> {
        fn ends_in_slice(self, len: usize) -> (usize, usize) { (self.start, self.end) }
    }
    impl SliceRange for ::std::ops::RangeFrom<usize> {
        fn ends_in_slice(self, len: usize) -> (usize, usize) { (self.start, len) }
    }
    impl SliceRange for ::std::ops::RangeTo<usize> {
        fn ends_in_slice(self, len: usize) -> (usize, usize) { (0, self.end) }
    }
    impl SliceRange for ::std::ops::RangeFull {
        fn ends_in_slice(self, len: usize) -> (usize, usize) { (0, len) }
    }
    impl SliceRange for ::std::ops::RangeInclusive<usize> {
        fn ends_in_slice(self, len: usize) -> (usize, usize) {
            if self.end == usize::MAX { (1, 0) }
            else { (if self.exhausted { self.end + 1 } else { self.start }, self.end + 1) }
        }
    }
    impl SliceRange for ::std::ops::RangeToInclusive<usize> {
        fn ends_in_slice(self, len: usize) -> (usize, usize) { if self.end == usize::MAX { (1, 0) } else { (0, self.end + 1) } }
    }

    // `s.get(range)` and the like, see `Methods.range_version`.
    pub fn get_range<T, R: SliceRange>(s: &[T], index: R) -> Option<&[T]> {
        let (start, end): (usize, usize) = index.ends_in_slice(s.len());
        if start <= end && end <= s.len() { Some(&s[start..end]) } else { None }
    }
    pub fn get_mut_range<T, R: SliceRange>(s: &mut [T], index: R) -> Option<&mut [T]> {
        let len: usize = s.len();
        let (start, end): (usize, usize) = index.ends_in_slice(len);
        if start <= end && end <= len { Some(&mut s[start..end]) } else { None }
    }
    pub unsafe fn get_unchecked_range<T, R: SliceRange>(s: &[T], index: R) -> &[T] {
        let (start, end): (usize, usize) = index.ends_in_slice(s.len());
        if end > s.len() { unsafe { ::std::hint::unreachable_unchecked() } }
        unsafe { ::std::slice::from_raw_parts(s.as_ptr().add(start), end.unchecked_sub(start)) }
    }
    pub unsafe fn get_unchecked_mut_range<T, R: SliceRange>(s: &mut [T], index: R) -> &mut [T] {
        let (start, end): (usize, usize) = index.ends_in_slice(s.len());
        if end > s.len() { unsafe { ::std::hint::unreachable_unchecked() } }
        unsafe { ::std::slice::from_raw_parts_mut(s.as_mut_ptr().add(start), end.unchecked_sub(start)) }
    }

    // The elements before those that are aligned for `U`, of those how many, and the rest.
    pub fn aligned<T, U>(ptr: *const T, len: usize) -> (usize, usize, usize) {
        let (a, b): (usize, usize) = (::std::mem::size_of::<T>(), ::std::mem::size_of::<U>());
        if a == 0 || b == 0 { return (len, 0, 0); }
        let first: usize = ptr.align_offset(::std::mem::align_of::<U>());
        if first > len { return (len, 0, 0); }
        let mut gcd: usize = a;
        let mut rest: usize = b;
        while rest != 0 {
            let next: usize = gcd % rest;
            gcd = rest;
            rest = next;
        }
        let block: usize = b / gcd;
        (first, (len - first) / block * (a / gcd), (len - first) % block)
    }

    impl<T> [T] {
        pub fn into_vec(self: Box<[T]>) -> Vec<T> {
            let len: usize = self.len();
            unsafe { Vec::from_raw_parts(Box::into_raw(self) as *mut T, len, len) }
        }
        pub fn iter(&self) -> Iter<'_, T> {
            Iter { ptr: self.as_ptr(), len: self.len(), marker: ::std::marker::PhantomData }
        }
        pub fn iter_mut(&mut self) -> IterMut<'_, T> {
            let len: usize = self.len();
            IterMut { ptr: self.as_mut_ptr(), len, marker: ::std::marker::PhantomData }
        }
        pub fn as_slice(&self) -> &[T] { self }
        pub fn as_mut_slice(&mut self) -> &mut [T] { self }
        pub unsafe fn split_at_unchecked(&self, mid: usize) -> (&[T], &[T]) {
            if mid > self.len() { unsafe { ::std::hint::unreachable_unchecked(); } }
            self.split_at(mid)
        }
        pub unsafe fn split_at_mut_unchecked(&mut self, mid: usize) -> (&mut [T], &mut [T]) {
            if mid > self.len() { unsafe { ::std::hint::unreachable_unchecked(); } }
            self.split_at_mut(mid)
        }
        pub fn as_ptr_range(&self) -> ::std::ops::Range<*const T> {
            let start: *const T = self.as_ptr();
            ::std::ops::Range { start, end: unsafe { start.add(self.len()) } }
        }
        pub fn as_mut_ptr_range(&mut self) -> ::std::ops::Range<*mut T> {
            let len: usize = self.len();
            let start: *mut T = self.as_mut_ptr();
            ::std::ops::Range { start, end: unsafe { start.add(len) } }
        }
        pub unsafe fn align_to<U>(&self) -> (&[T], &[U], &[T]) {
            let (start, len): (*const T, usize) = (self.as_ptr(), self.len());
            let (first, middle, last): (usize, usize, usize) = ::std::slice::aligned::<T, U>(start, len);
            unsafe {
                (::std::slice::from_raw_parts(start, first),
                 if middle == 0 { &[] } else { ::std::slice::from_raw_parts(start.add(first) as *const U, middle) },
                 ::std::slice::from_raw_parts(start.add(len - last), last))
            }
        }
        pub unsafe fn align_to_mut<U>(&mut self) -> (&mut [T], &mut [U], &mut [T]) {
            let len: usize = self.len();
            let start: *mut T = self.as_mut_ptr();
            let (first, middle, last): (usize, usize, usize) = ::std::slice::aligned::<T, U>(start as *const T, len);
            unsafe {
                (::std::slice::from_raw_parts_mut(start, first),
                 if middle == 0 { &mut [] } else { ::std::slice::from_raw_parts_mut(start.add(first) as *mut U, middle) },
                 ::std::slice::from_raw_parts_mut(start.add(len - last), last))
            }
        }
        pub fn reverse(&mut self) {
            let n: usize = self.len();
            let p: *mut T = self.as_mut_ptr();
            let mut i: usize = 0;
            while i < n / 2 {
                unsafe { ::std::mem::swap(&mut *p.add(i), &mut *p.add(n - 1 - i)); }
                i += 1;
            }
        }
        pub fn first(&self) -> Option<&T> { self.get(0) }
        pub fn first_mut(&mut self) -> Option<&mut T> { self.get_mut(0) }
        pub fn last_mut(&mut self) -> Option<&mut T> {
            let len: usize = self.len();
            if len == 0 { None } else { Some(&mut self[len - 1]) }
        }
        pub fn split_at_checked(&self, mid: usize) -> Option<(&[T], &[T])> {
            if mid <= self.len() { Some(self.split_at(mid)) } else { None }
        }
        pub fn split_at_mut_checked(&mut self, mid: usize) -> Option<(&mut [T], &mut [T])> {
            if mid <= self.len() { Some(self.split_at_mut(mid)) } else { None }
        }
        pub fn split_first(&self) -> Option<(&T, &[T])> { match self { [first, rest @ ..] => Some((first, rest)), _ => None } }
        pub fn split_last(&self) -> Option<(&T, &[T])> { match self { [rest @ .., last] => Some((last, rest)), _ => None } }
        pub fn split_first_mut(&mut self) -> Option<(&mut T, &mut [T])> {
            match self { [first, rest @ ..] => Some((first, rest)), _ => None }
        }
        pub fn split_last_mut(&mut self) -> Option<(&mut T, &mut [T])> {
            match self { [rest @ .., last] => Some((last, rest)), _ => None }
        }
        pub fn element_offset(&self, element: &T) -> Option<usize> {
            let size: usize = ::std::mem::size_of::<T>();
            if size == 0 { panic!("elements are zero-sized"); }
            let d: usize = (element as *const T).addr().wrapping_sub(self.as_ptr().addr());
            if d % size != 0 { None } else if d / size < self.len() { Some(d / size) } else { None }
        }
        pub fn swap_with_slice(&mut self, other: &mut [T]) {
            if self.len() != other.len() { panic!("destination and source slices have different lengths"); }
            unsafe { ::std::ptr::swap_nonoverlapping(self.as_mut_ptr(), other.as_mut_ptr(), self.len()); }
        }
        pub fn first_chunk<const N: usize>(&self) -> Option<&[T; N]> {
            if self.len() < N { None } else { Some(unsafe { &*(self.as_ptr() as *const [T; N]) }) }
        }
        pub fn first_chunk_mut<const N: usize>(&mut self) -> Option<&mut [T; N]> {
            if self.len() < N { None } else { Some(unsafe { &mut *(self.as_mut_ptr() as *mut [T; N]) }) }
        }
        pub fn as_array<const N: usize>(&self) -> Option<&[T; N]> {
            if self.len() == N { Some(unsafe { &*(self.as_ptr() as *const [T; N]) }) } else { None }
        }
        pub fn as_mut_array<const N: usize>(&mut self) -> Option<&mut [T; N]> {
            if self.len() == N { Some(unsafe { &mut *(self.as_mut_ptr() as *mut [T; N]) }) } else { None }
        }
        pub fn last_chunk<const N: usize>(&self) -> Option<&[T; N]> { match self.split_last_chunk::<N>() { Some((_, last)) => Some(last), None => None } }
        pub fn last_chunk_mut<const N: usize>(&mut self) -> Option<&mut [T; N]> {
            match self.split_last_chunk_mut::<N>() { Some((_, last)) => Some(last), None => None }
        }
        pub fn split_first_chunk<const N: usize>(&self) -> Option<(&[T; N], &[T])> {
            if self.len() < N { return None; }
            let (first, rest): (&[T], &[T]) = self.split_at(N);
            Some((unsafe { &*(first.as_ptr() as *const [T; N]) }, rest))
        }
        pub fn split_first_chunk_mut<const N: usize>(&mut self) -> Option<(&mut [T; N], &mut [T])> {
            if self.len() < N { return None; }
            let (first, rest): (&mut [T], &mut [T]) = self.split_at_mut(N);
            Some((unsafe { &mut *(first.as_mut_ptr() as *mut [T; N]) }, rest))
        }
        pub fn split_last_chunk<const N: usize>(&self) -> Option<(&[T], &[T; N])> {
            if self.len() < N { return None; }
            let (rest, last): (&[T], &[T]) = self.split_at(self.len() - N);
            Some((rest, unsafe { &*(last.as_ptr() as *const [T; N]) }))
        }
        pub fn split_last_chunk_mut<const N: usize>(&mut self) -> Option<(&mut [T], &mut [T; N])> {
            let len: usize = self.len();
            if len < N { return None; }
            let (rest, last): (&mut [T], &mut [T]) = self.split_at_mut(len - N);
            Some((rest, unsafe { &mut *(last.as_mut_ptr() as *mut [T; N]) }))
        }
        pub fn chunks(&self, chunk_size: usize) -> Chunks<'_, T> {
            if chunk_size == 0 { panic!("chunk size must be non-zero"); }
            Chunks { v: self, chunk_size }
        }
        pub fn chunks_mut(&mut self, chunk_size: usize) -> ChunksMut<'_, T> {
            if chunk_size == 0 { panic!("chunk size must be non-zero"); }
            ChunksMut { v: self, chunk_size, marker: ::std::marker::PhantomData }
        }
        pub fn chunks_exact(&self, chunk_size: usize) -> ChunksExact<'_, T> {
            if chunk_size == 0 { panic!("chunk size must be non-zero"); }
            let (first, rest): (&[T], &[T]) = self.split_at(self.len() - self.len() % chunk_size);
            ChunksExact { iter: first.chunks(chunk_size), rem: rest }
        }
        pub fn chunks_exact_mut(&mut self, chunk_size: usize) -> ChunksExactMut<'_, T> {
            if chunk_size == 0 { panic!("chunk size must be non-zero"); }
            let len: usize = self.len();
            let (first, rest): (&mut [T], &mut [T]) = self.split_at_mut(len - len % chunk_size);
            ChunksExactMut { iter: first.chunks_mut(chunk_size), rem: rest }
        }
        pub fn windows(&self, size: usize) -> Windows<'_, T> {
            if size == 0 { panic!("window size must be non-zero"); }
            Windows { v: self, size }
        }
        pub fn rotate_left(&mut self, mid: usize) {
            let len: usize = self.len();
            if mid > len { panic!("assertion failed: mid <= self.len()"); }
            {
                let (a, b): (&mut [T], &mut [T]) = self.split_at_mut(mid);
                a.reverse();
                b.reverse();
            }
            self.reverse();
        }
        pub fn rotate_right(&mut self, k: usize) {
            let len: usize = self.len();
            if k > len { panic!("assertion failed: k <= self.len()"); }
            self.rotate_left(len - k);
        }
        pub fn fill_with<F: FnMut() -> T>(&mut self, mut f: F) { for x in self.iter_mut() { *x = f(); } }
        pub unsafe fn get_disjoint_unchecked_mut<const N: usize>(&mut self, indices: [usize; N]) -> [&mut T; N] {
            let (p, len): (*mut T, usize) = (self.as_mut_ptr(), self.len());
            ::std::array::from_fn(|i| {
                if indices[i] >= len { unsafe { ::std::hint::unreachable_unchecked() } }
                unsafe { &mut *p.add(indices[i]) }
            })
        }
        pub fn get_disjoint_mut<const N: usize>(&mut self, indices: [usize; N]) -> Result<[&mut T; N], GetDisjointMutError> {
            let mut i: usize = 0;
            while i < N {
                if indices[i] >= self.len() { return Err(GetDisjointMutError::IndexOutOfBounds); }
                let mut j: usize = 0;
                while j < i {
                    if indices[i] == indices[j] { return Err(GetDisjointMutError::OverlappingIndices); }
                    j += 1;
                }
                i += 1;
            }
            Ok(unsafe { self.get_disjoint_unchecked_mut(indices) })
        }
        // Of several elements that are equal, the one that Rust finds.
        pub fn binary_search_by<F: FnMut(&T) -> ::std::cmp::Ordering>(&self, mut f: F) -> Result<usize, usize> {
            let mut size: usize = self.len();
            if size == 0 { return Err(0); }
            let mut base: usize = 0;
            while size > 1 {
                let half: usize = size / 2;
                if f(&self[base + half]).is_le() { base += half; }
                size -= half;
            }
            let order: ::std::cmp::Ordering = f(&self[base]);
            if order.is_eq() { Ok(base) } else if order.is_lt() { Err(base + 1) } else { Err(base) }
        }
        pub fn binary_search_by_key<B: Ord, F: FnMut(&T) -> B>(&self, b: &B, mut f: F) -> Result<usize, usize> {
            self.binary_search_by(|k: &T| f(k).cmp(b))
        }
        pub fn partition_point<P: FnMut(&T) -> bool>(&self, mut pred: P) -> usize {
            let found: Result<usize, usize> =
                self.binary_search_by(|x: &T| if pred(x) { ::std::cmp::Ordering::Less } else { ::std::cmp::Ordering::Greater });
            match found { Ok(i) => i, Err(i) => i }
        }
        pub fn sort_by<F: FnMut(&T, &T) -> ::std::cmp::Ordering>(&mut self, mut compare: F) {
            ::std::slice::sort_by_less(self, |a: &T, b: &T| compare(a, b).is_lt())
        }
        pub fn sort_by_key<K: Ord, F: FnMut(&T) -> K>(&mut self, mut f: F) {
            ::std::slice::sort_by_less(self, |a: &T, b: &T| f(a) < f(b))
        }
        pub fn sort_unstable_by<F: FnMut(&T, &T) -> ::std::cmp::Ordering>(&mut self, mut compare: F) {
            ::std::slice::sort_by_less(self, |a: &T, b: &T| compare(a, b).is_lt())
        }
        pub fn sort_unstable_by_key<K: Ord, F: FnMut(&T) -> K>(&mut self, mut f: F) {
            ::std::slice::sort_by_less(self, |a: &T, b: &T| f(a) < f(b))
        }
        pub fn as_chunks<const N: usize>(&self) -> (&[[T; N]], &[T]) {
            if N == 0 { panic!("chunk size must be non-zero"); }
            let (chunks, rest): (&[T], &[T]) = self.split_at(self.len() / N * N);
            (unsafe { ::std::slice::from_raw_parts(chunks.as_ptr() as *const [T; N], chunks.len() / N) }, rest)
        }
        pub fn as_chunks_mut<const N: usize>(&mut self) -> (&mut [[T; N]], &mut [T]) {
            if N == 0 { panic!("chunk size must be non-zero"); }
            let len: usize = self.len();
            let (chunks, rest): (&mut [T], &mut [T]) = self.split_at_mut(len / N * N);
            (unsafe { ::std::slice::from_raw_parts_mut(chunks.as_mut_ptr() as *mut [T; N], len / N) }, rest)
        }
        pub fn last(&self) -> Option<&T> {
            if self.is_empty() { None } else { Some(&self[self.len() - 1]) }
        }
        pub fn get(&self, index: usize) -> Option<&T> {
            if index < self.len() { Some(&self[index]) } else { None }
        }
        pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
            if index < self.len() { Some(&mut self[index]) } else { None }
        }
        pub unsafe fn get_unchecked(&self, index: usize) -> &T {
            if index >= self.len() { unsafe { ::std::hint::unreachable_unchecked() } }
            unsafe { &*self.as_ptr().add(index) }
        }
        pub unsafe fn get_unchecked_mut(&mut self, index: usize) -> &mut T {
            if index >= self.len() { unsafe { ::std::hint::unreachable_unchecked() } }
            unsafe { &mut *self.as_mut_ptr().add(index) }
        }
    }
    // Elements that are written to their place in the end, also if a comparison panics.
    pub struct Gap<T> { src: *const T, dst: *mut T, len: usize }
    impl<T> Drop for Gap<T> {
        fn drop(&mut self) { unsafe { ::std::ptr::copy_nonoverlapping(self.src, self.dst, self.len); } }
    }

    // Up to 20 elements the comparisons are those of Rust, for all the functions that sort.
    pub fn sort_by_less<T, F: FnMut(&T, &T) -> bool>(v: &mut [T], mut is_less: F) {
        let len: usize = v.len();
        if ::std::mem::size_of::<T>() == 0 || len < 2 { return; }
        let p: *mut T = v.as_mut_ptr();
        let mut start: usize = 0;
        while start < len {
            let end: usize = len.min(start + 20);
            let mut tail: usize = start + 1;
            while tail < end {
                let mut sift: usize = tail - 1;
                unsafe {
                    if is_less(&*p.add(tail), &*p.add(sift)) {
                        let x: ::std::mem::ManuallyDrop<T> = ::std::mem::ManuallyDrop::new(::std::ptr::read(p.add(tail)));
                        let mut gap: Gap<T> = Gap { src: &*x, dst: p.add(tail), len: 1 };
                        loop {
                            ::std::ptr::copy_nonoverlapping(p.add(sift) as *const T, gap.dst, 1);
                            gap.dst = p.add(sift);
                            if sift == start { break; }
                            sift -= 1;
                            if !is_less(&*x, &*p.add(sift)) { break; }
                        }
                    }
                }
                tail += 1;
            }
            start = end;
        }
        if len <= 20 { return; }
        // Runs that are sorted are merged, the first of two from a copy.
        let mut copy: Vec<T> = Vec::with_capacity(len);
        let mut width: usize = 20;
        while width < len {
            let mut start: usize = 0;
            while start + width < len {
                let end: usize = len.min(start + 2 * width);
                let mut right: usize = start + width;
                unsafe {
                    ::std::ptr::copy_nonoverlapping(p.add(start) as *const T, copy.as_mut_ptr(), width);
                    let mut left: Gap<T> = Gap { src: copy.as_ptr(), dst: p.add(start), len: width };
                    while left.len > 0 && right < end {
                        if is_less(&*p.add(right), &*left.src) {
                            ::std::ptr::copy_nonoverlapping(p.add(right) as *const T, left.dst, 1);
                            right += 1;
                        } else {
                            ::std::ptr::copy_nonoverlapping(left.src, left.dst, 1);
                            left.src = left.src.add(1);
                            left.len -= 1;
                        }
                        left.dst = left.dst.add(1);
                    }
                }
                start = end;
            }
            width *= 2;
        }
    }

    impl<T> [T] {
        pub fn sort(&mut self) where T: Ord { ::std::slice::sort_by_less(self, |a: &T, b: &T| *a < *b) }
        pub fn sort_unstable(&mut self) where T: Ord { ::std::slice::sort_by_less(self, |a: &T, b: &T| *a < *b) }
        pub fn is_sorted(&self) -> bool where T: PartialOrd {
            let mut i: usize = 1;
            while i < self.len() {
                if !(self[i - 1] <= self[i]) { return false; }
                i += 1;
            }
            true
        }
        pub fn binary_search(&self, x: &T) -> Result<usize, usize> where T: Ord { self.binary_search_by(|p: &T| p.cmp(x)) }
        pub fn contains(&self, x: &T) -> bool where T: PartialEq {
            for y in self.iter() { if *y == *x { return true; } }
            false
        }
        pub fn starts_with(&self, needle: &[T]) -> bool where T: PartialEq {
            let n: usize = needle.len();
            self.len() >= n && *needle == self[..n]
        }
        pub fn ends_with(&self, needle: &[T]) -> bool where T: PartialEq {
            let (m, n): (usize, usize) = (self.len(), needle.len());
            m >= n && *needle == self[m - n..]
        }
        pub fn fill(&mut self, value: T) where T: Clone { for x in self.iter_mut() { *x = value.clone(); } }
        pub fn to_vec(&self) -> Vec<T> where T: Clone {
            let mut v: Vec<T> = Vec::with_capacity(self.len());
            for x in self.iter() { v.push(x.clone()); }
            v
        }
        pub fn clone_from_slice(&mut self, src: &[T]) where T: Clone {
            if self.len() != src.len() { panic!("destination and source slices have different lengths"); }
            let mut i: usize = 0;
            while i < self.len() {
                self[i].clone_from(&src[i]);
                i += 1;
            }
        }
        pub fn copy_from_slice(&mut self, src: &[T]) where T: Copy {
            if self.len() != src.len() { panic!("copy_from_slice: the lengths are different"); }
            unsafe { ::std::ptr::copy_nonoverlapping(src.as_ptr(), self.as_mut_ptr(), self.len()); }
        }
        pub fn copy_within<R: ::std::slice::SliceRange>(&mut self, src: R, dest: usize) where T: Copy {
            let len: usize = self.len();
            let (start, end): (usize, usize) = src.ends_in_slice(len);
            if start > end { panic!("slice index starts after its end"); }
            if end > len { panic!("range end index out of range for slice"); }
            if dest > len - (end - start) { panic!("dest is out of bounds"); }
            unsafe {
                let p: *mut T = self.as_mut_ptr();
                ::std::ptr::copy(p.add(start), p.add(dest), end - start);
            }
        }
    }
    impl<T, const N: usize> [[T; N]] {
        pub fn as_flattened(&self) -> &[T] {
            unsafe { ::std::slice::from_raw_parts(self.as_ptr() as *const T, self.len() * N) }
        }
        pub fn as_flattened_mut(&mut self) -> &mut [T] {
            let len: usize = self.len() * N;
            unsafe { ::std::slice::from_raw_parts_mut(self.as_mut_ptr() as *mut T, len) }
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum GetDisjointMutError { IndexOutOfBounds, OverlappingIndices }

    pub struct Chunks<'a, T> { v: &'a [T], chunk_size: usize }
    impl<'a, T> Iterator for Chunks<'a, T> {
        type Item = &'a [T];
        fn next(&mut self) -> Option<&'a [T]> {
            if self.v.is_empty() { return None; }
            let (first, rest): (&'a [T], &'a [T]) = self.v.split_at(self.chunk_size.min(self.v.len()));
            self.v = rest;
            Some(first)
        }
        fn next_back(&mut self) -> Option<&'a [T]> {
            if self.v.is_empty() { return None; }
            let last: usize = self.v.len() % self.chunk_size;
            let (rest, last): (&'a [T], &'a [T]) = self.v.split_at(self.v.len() - if last == 0 { self.chunk_size } else { last });
            self.v = rest;
            Some(last)
        }
        fn len(&self) -> usize { self.v.len().div_ceil(self.chunk_size) }
        fn size_hint(&self) -> (usize, Option<usize>) { (self.len(), Some(self.len())) }
        fn trusted_len(&self) -> Option<usize> { Some(self.len()) }
    }
    pub struct ChunksMut<'a, T> { v: *mut [T], chunk_size: usize, marker: ::std::marker::PhantomData<&'a mut T> }
    impl<'a, T> Iterator for ChunksMut<'a, T> {
        type Item = &'a mut [T];
        fn next(&mut self) -> Option<&'a mut [T]> {
            let len: usize = self.v.len();
            if len == 0 { return None; }
            let size: usize = self.chunk_size.min(len);
            unsafe {
                let p: *mut T = self.v as *mut T;
                self.v = ::std::ptr::slice_from_raw_parts_mut(p.add(size), len - size);
                Some(&mut *::std::ptr::slice_from_raw_parts_mut(p, size))
            }
        }
        fn next_back(&mut self) -> Option<&'a mut [T]> {
            let len: usize = self.v.len();
            if len == 0 { return None; }
            let size: usize = if len % self.chunk_size == 0 { self.chunk_size } else { len % self.chunk_size };
            unsafe {
                let p: *mut T = self.v as *mut T;
                self.v = ::std::ptr::slice_from_raw_parts_mut(p, len - size);
                Some(&mut *::std::ptr::slice_from_raw_parts_mut(p.add(len - size), size))
            }
        }
        fn len(&self) -> usize { self.v.len().div_ceil(self.chunk_size) }
        fn size_hint(&self) -> (usize, Option<usize>) { (self.len(), Some(self.len())) }
        fn trusted_len(&self) -> Option<usize> { Some(self.len()) }
    }
    pub struct ChunksExact<'a, T> { iter: Chunks<'a, T>, rem: &'a [T] }
    impl<'a, T> ChunksExact<'a, T> {
        pub fn remainder(&self) -> &'a [T] { self.rem }
    }
    impl<'a, T> Iterator for ChunksExact<'a, T> {
        type Item = &'a [T];
        fn next(&mut self) -> Option<&'a [T]> { self.iter.next() }
        fn next_back(&mut self) -> Option<&'a [T]> { self.iter.next_back() }
        fn len(&self) -> usize { self.iter.len() }
        fn size_hint(&self) -> (usize, Option<usize>) { (self.len(), Some(self.len())) }
        fn trusted_len(&self) -> Option<usize> { Some(self.len()) }
    }
    pub struct ChunksExactMut<'a, T> { iter: ChunksMut<'a, T>, rem: &'a mut [T] }
    impl<'a, T> ChunksExactMut<'a, T> {
        pub fn into_remainder(self) -> &'a mut [T] { self.rem }
    }
    impl<'a, T> Iterator for ChunksExactMut<'a, T> {
        type Item = &'a mut [T];
        fn next(&mut self) -> Option<&'a mut [T]> { self.iter.next() }
        fn next_back(&mut self) -> Option<&'a mut [T]> { self.iter.next_back() }
        fn len(&self) -> usize { self.iter.len() }
        fn size_hint(&self) -> (usize, Option<usize>) { (self.len(), Some(self.len())) }
        fn trusted_len(&self) -> Option<usize> { Some(self.len()) }
    }
    pub struct Windows<'a, T> { v: &'a [T], size: usize }
    impl<'a, T> Iterator for Windows<'a, T> {
        type Item = &'a [T];
        fn next(&mut self) -> Option<&'a [T]> {
            if self.size > self.v.len() { return None; }
            let window: &'a [T] = &self.v[..self.size];
            self.v = &self.v[1..];
            Some(window)
        }
        fn next_back(&mut self) -> Option<&'a [T]> {
            if self.size > self.v.len() { return None; }
            let window: &'a [T] = &self.v[self.v.len() - self.size..];
            self.v = &self.v[..self.v.len() - 1];
            Some(window)
        }
        fn len(&self) -> usize { if self.size > self.v.len() { 0 } else { self.v.len() - self.size + 1 } }
        fn size_hint(&self) -> (usize, Option<usize>) { (self.len(), Some(self.len())) }
        fn trusted_len(&self) -> Option<usize> { Some(self.len()) }
    }
}

mod array {
    #[derive(Clone, Copy, Debug)]
    pub struct TryFromSliceError(());

    pub fn repeat<T: Clone, const N: usize>(val: T) -> [T; N] {
        let mut val: Option<T> = Some(val);
        ::std::array::from_fn(|i: usize| if i + 1 == N { val.take().unwrap() } else {
            match &val { Some(x) => x.clone(), None => unreachable!() }
        })
    }

    // Elements that are dropped if a function panics while an array is made.
    pub struct Rest<T> { ptr: *mut T, start: usize, end: usize }
    impl<T> Drop for Rest<T> {
        fn drop(&mut self) {
            while self.start < self.end {
                let p: *mut T = unsafe { self.ptr.add(self.start) };
                self.start += 1;
                unsafe { ::std::ptr::drop_in_place(p); }
            }
        }
    }

    pub fn from_fn<T, const N: usize, F: FnMut(usize) -> T>(mut f: F) -> [T; N] {
        let mut array: ::std::mem::MaybeUninit<[T; N]> = ::std::mem::MaybeUninit::uninit();
        let mut done: Rest<T> = Rest { ptr: array.as_mut_ptr() as *mut T, start: 0, end: 0 };
        while done.end < N {
            let x: T = f(done.end);
            unsafe { ::std::ptr::write(done.ptr.add(done.end), x); }
            done.end += 1;
        }
        ::std::mem::forget(done);
        unsafe { array.assume_init() }
    }

    impl<T, const N: usize> [T; N] {
        pub fn map<U, F: FnMut(T) -> U>(self, mut f: F) -> [U; N] {
            let mut old: ::std::mem::ManuallyDrop<[T; N]> = ::std::mem::ManuallyDrop::new(self);
            let mut rest: Rest<T> = Rest { ptr: (&raw mut *old) as *mut T, start: 0, end: N };
            ::std::array::from_fn(|i| {
                let x: T = unsafe { ::std::ptr::read(rest.ptr.add(i)) };
                rest.start = i + 1;
                f(x)
            })
        }
        pub fn each_ref(&self) -> [&T; N] {
            let p: *const T = self as *const [T; N] as *const T;
            ::std::array::from_fn(|i| unsafe { &*p.add(i) })
        }
        pub fn each_mut(&mut self) -> [&mut T; N] {
            let p: *mut T = self as *mut [T; N] as *mut T;
            ::std::array::from_fn(|i| unsafe { &mut *p.add(i) })
        }
    }
}

mod vec {
    pub fn from_elem<T: Clone>(elem: T, n: usize) -> Vec<T> {
        let mut v: Vec<T> = Vec::with_capacity(n);
        let mut i: usize = 1;
        while i < n {
            v.push(elem.clone());
            i += 1;
        }
        if n > 0 { v.push(elem); }
        v
    }

    // The elements from `start` up to `end` are left; the vector itself has none.
    pub struct IntoIter<T> { vec: Vec<T>, start: usize, end: usize }

    impl<T> Iterator for IntoIter<T> {
        type Item = T;
        fn next(&mut self) -> Option<T> {
            if self.start == self.end { None } else {
                let i: usize = self.start;
                self.start += 1;
                Some(unsafe { ::std::ptr::read(self.vec.as_ptr().add(i)) })
            }
        }
        fn next_back(&mut self) -> Option<T> {
            if self.start == self.end { None } else {
                self.end -= 1;
                Some(unsafe { ::std::ptr::read(self.vec.as_ptr().add(self.end)) })
            }
        }
        fn len(&self) -> usize { self.end - self.start }
        fn size_hint(&self) -> (usize, Option<usize>) { (self.len(), Some(self.len())) }
        fn trusted_len(&self) -> Option<usize> { Some(self.len()) }
    }
    impl<T> IntoIter<T> {
        pub fn as_slice(&self) -> &[T] { unsafe { ::std::slice::from_raw_parts(self.vec.as_ptr().add(self.start), self.end - self.start) } }
        pub fn as_mut_slice(&mut self) -> &mut [T] {
            unsafe { ::std::slice::from_raw_parts_mut(self.vec.as_mut_ptr().add(self.start), self.end - self.start) }
        }
    }
    impl<T> Drop for IntoIter<T> {
        fn drop(&mut self) {
            unsafe {
                let p: *mut T = self.vec.as_mut_ptr().add(self.start);
                ::std::ptr::drop_in_place(::std::ptr::slice_from_raw_parts_mut(p, self.end - self.start));
            }
        }
    }

    pub struct Drain<'a, T> { tail_start: usize, tail_len: usize, iter: ::std::slice::Iter<'a, T>, vec: ::std::ptr::NonNull<Vec<T>> }

    impl<'a, T> Iterator for Drain<'a, T> {
        type Item = T;
        fn next(&mut self) -> Option<T> {
            match self.iter.next() { Some(x) => Some(unsafe { ::std::ptr::read(x as *const T) }), None => None }
        }
        fn next_back(&mut self) -> Option<T> {
            match self.iter.next_back() { Some(x) => Some(unsafe { ::std::ptr::read(x as *const T) }), None => None }
        }
        fn len(&self) -> usize { self.iter.len() }
        fn size_hint(&self) -> (usize, Option<usize>) { (self.iter.len(), Some(self.iter.len())) }
        fn trusted_len(&self) -> Option<usize> { Some(self.iter.len()) }
    }
    impl<'a, T> Drain<'a, T> {
        pub fn as_slice(&self) -> &[T] { self.iter.as_slice() }
    }
    // Moves the elements behind a `Drain` to their place, also if a drop panics.
    pub struct Tail<T> { start: usize, len: usize, vec: ::std::ptr::NonNull<Vec<T>> }
    impl<T> Drop for Tail<T> {
        fn drop(&mut self) {
            if self.len > 0 {
                unsafe {
                    let vec: &mut Vec<T> = self.vec.as_mut();
                    let start: usize = vec.len();
                    if self.start != start {
                        let from: *const T = vec.as_ptr().add(self.start);
                        ::std::ptr::copy(from, vec.as_mut_ptr().add(start), self.len);
                    }
                    vec.set_len(start + self.len);
                }
            }
        }
    }
    impl<'a, T> Drop for Drain<'a, T> {
        fn drop(&mut self) {
            let _tail: Tail<T> = Tail { start: self.tail_start, len: self.tail_len, vec: self.vec };
            let len: usize = self.iter.len();
            if len > 0 {
                unsafe {
                    let p: *mut T = self.vec.as_mut().as_mut_ptr();
                    let start: usize = if ::std::mem::size_of::<T>() == 0 { 0 } else { self.iter.ptr.offset_from(p as *const T) as usize };
                    ::std::ptr::drop_in_place(::std::ptr::slice_from_raw_parts_mut(p.add(start), len));
                }
            }
        }
    }

    // What `retain` has done so far.
    pub struct Retained<'a, T> { v: &'a mut Vec<T>, processed: usize, deleted: usize, len: usize }
    impl<'a, T> Drop for Retained<'a, T> {
        fn drop(&mut self) {
            unsafe {
                if self.deleted > 0 {
                    let p: *mut T = self.v.as_mut_ptr();
                    ::std::ptr::copy(p.add(self.processed) as *const T, p.add(self.processed - self.deleted), self.len - self.processed);
                }
                self.v.set_len(self.len - self.deleted);
            }
        }
    }

    impl<T> Vec<T> {
        pub fn into_iter(mut self) -> IntoIter<T> {
            let end: usize = self.len();
            unsafe { self.set_len(0); }
            IntoIter { vec: self, start: 0, end }
        }
        pub fn push(&mut self, value: T) {
            let len: usize = self.len();
            if len == self.capacity() { self.reserve(1); }
            unsafe {
                ::std::ptr::write(self.as_mut_ptr().add(len), value);
                self.set_len(len + 1);
            }
        }
        pub fn pop(&mut self) -> Option<T> {
            if self.is_empty() { None } else {
                unsafe {
                    self.set_len(self.len() - 1);
                    Some(::std::ptr::read(self.as_ptr().add(self.len())))
                }
            }
        }
        pub fn is_empty(&self) -> bool { self.len() == 0 }
        pub fn insert(&mut self, index: usize, element: T) {
            let len: usize = self.len();
            if index > len { panic!("insertion index should be <= len"); }
            if len == self.capacity() { self.reserve(1); }
            unsafe {
                let p: *mut T = self.as_mut_ptr().add(index);
                if index < len { ::std::ptr::copy(p, p.add(1), len - index); }
                ::std::ptr::write(p, element);
                self.set_len(len + 1);
            }
        }
        pub fn remove(&mut self, index: usize) -> T {
            let len: usize = self.len();
            if index >= len { panic!("removal index should be < len"); }
            unsafe {
                let p: *mut T = self.as_mut_ptr().add(index);
                let value: T = ::std::ptr::read(p);
                ::std::ptr::copy(p.add(1), p, len - index - 1);
                self.set_len(len - 1);
                value
            }
        }
        pub fn truncate(&mut self, len: usize) {
            let old: usize = self.len();
            if len < old {
                unsafe {
                    let p: *mut T = self.as_mut_ptr();
                    self.set_len(len);
                    let mut i: usize = len;
                    while i < old {
                        ::std::ptr::drop_in_place(p.add(i));
                        i += 1;
                    }
                }
            }
        }
        pub fn clear(&mut self) { self.truncate(0); }
        pub fn reserve_exact(&mut self, additional: usize) { self.reserve(additional); }
        pub fn split_off(&mut self, at: usize) -> Vec<T> {
            let len: usize = self.len();
            if at > len { panic!("`at` split index should be <= len"); }
            let mut other: Vec<T> = Vec::with_capacity(len - at);
            unsafe {
                self.set_len(at);
                other.set_len(len - at);
                ::std::ptr::copy_nonoverlapping(self.as_ptr().add(at), other.as_mut_ptr(), len - at);
            }
            other
        }
        pub fn resize_with<F: FnMut() -> T>(&mut self, new_len: usize, mut f: F) {
            let len: usize = self.len();
            if new_len <= len { self.truncate(new_len); } else {
                self.reserve(new_len - len);
                while self.len() < new_len { self.push(f()); }
            }
        }
        pub fn retain<F: FnMut(&T) -> bool>(&mut self, mut f: F) { self.retain_mut(|x: &mut T| f(&*x)) }
        // If `f` or a drop panics, the elements that are left are moved together all the same.
        pub fn retain_mut<F: FnMut(&mut T) -> bool>(&mut self, mut f: F) {
            let len: usize = self.len();
            if len == 0 { return; }
            unsafe {
                self.set_len(0);
                let mut g: ::std::vec::Retained<'_, T> = ::std::vec::Retained { v: self, processed: 0, deleted: 0, len };
                while g.processed < len {
                    let p: *mut T = g.v.as_mut_ptr().add(g.processed);
                    if f(&mut *p) {
                        if g.deleted > 0 { ::std::ptr::copy_nonoverlapping(p as *const T, p.sub(g.deleted), 1); }
                        g.processed += 1;
                    } else {
                        g.processed += 1;
                        g.deleted += 1;
                        ::std::ptr::drop_in_place(p);
                    }
                }
            }
        }
        pub fn drain<R: ::std::slice::SliceRange>(&mut self, range: R) -> Drain<'_, T> {
            let len: usize = self.len();
            let (start, end): (usize, usize) = range.ends_in_slice(len);
            if start > end { panic!("slice index starts after its end"); }
            if end > len { panic!("range end index out of range for slice"); }
            unsafe {
                self.set_len(start);
                let iter: ::std::slice::Iter<'_, T> = ::std::slice::from_raw_parts(self.as_ptr().add(start), end - start).iter();
                Drain { tail_start: end, tail_len: len - end, iter, vec: ::std::ptr::NonNull::from(self) }
            }
        }
        pub fn extract_if<F: FnMut(&mut T) -> bool, R: ::std::slice::SliceRange>(&mut self, range: R, filter: F) -> ExtractIf<'_, T, F> {
            let old_len: usize = self.len();
            let (start, end): (usize, usize) = range.ends_in_slice(old_len);
            if start > end { panic!("slice index starts after its end"); }
            if end > old_len { panic!("range end index out of range for slice"); }
            unsafe { self.set_len(0); }
            ExtractIf { vec: self, idx: start, end, del: 0, old_len, pred: filter }
        }
        pub fn extend<I>(&mut self, iter: I) { ::std::iter::extend(self, iter) }
        // The items of `iter` are references, see `Methods.extend_items`.
        pub fn extend__2<I>(&mut self, iter: I) where T: Copy { ::std::iter::extend_copies(self, iter) }
        pub fn into_raw_parts(self) -> (*mut T, usize, usize) {
            let mut v: ::std::mem::ManuallyDrop<Vec<T>> = ::std::mem::ManuallyDrop::new(self);
            (v.as_mut_ptr(), v.len(), v.capacity())
        }
        pub fn shrink_to_fit(&mut self) { self.shrink_to(0); }
        pub fn shrink_to(&mut self, min_capacity: usize) {
            let len: usize = self.len();
            let capacity: usize = len.max(min_capacity);
            if capacity < self.capacity() {
                let mut v: Vec<T> = Vec::with_capacity(capacity);
                v.append(self);
                *self = v;
            }
        }
        pub fn pop_if<F: FnOnce(&mut T) -> bool>(&mut self, predicate: F) -> Option<T> {
            let taken: bool = match self.last_mut() { Some(last) => predicate(last), None => false };
            if taken { self.pop() } else { None }
        }
        // The guard moves the elements that are left together if `same_bucket` or a drop panics.
        pub fn dedup_by<F: FnMut(&mut T, &mut T) -> bool>(&mut self, mut same_bucket: F) {
            let len: usize = self.len();
            if len < 2 { return; }
            unsafe {
                let start: *mut T = self.as_mut_ptr();
                let mut g: Retained<'_, T> = Retained { v: self, processed: 1, deleted: 0, len };
                while g.processed < len {
                    let p: *mut T = start.add(g.processed);
                    if same_bucket(&mut *p, &mut *start.add(g.processed - g.deleted - 1)) {
                        g.processed += 1;
                        g.deleted += 1;
                        ::std::ptr::drop_in_place(p);
                    } else {
                        if g.deleted > 0 { ::std::ptr::copy_nonoverlapping(p as *const T, p.sub(g.deleted), 1); }
                        g.processed += 1;
                    }
                }
            }
        }
        pub fn dedup_by_key<F: FnMut(&mut T) -> K, K: PartialEq>(&mut self, mut key: F) {
            self.dedup_by(|a: &mut T, b: &mut T| key(a) == key(b))
        }
        pub fn dedup(&mut self) where T: PartialEq { self.dedup_by(|a: &mut T, b: &mut T| *a == *b) }
        pub fn as_slice(&self) -> &[T] { self }
        pub fn as_mut_slice(&mut self) -> &mut [T] { self }
        pub fn spare_capacity_mut(&mut self) -> &mut [::std::mem::MaybeUninit<T>] {
            let (len, capacity): (usize, usize) = (self.len(), self.capacity());
            unsafe {
                let p: *mut T = self.as_mut_ptr().add(len);
                ::std::slice::from_raw_parts_mut(p as *mut ::std::mem::MaybeUninit<T>, capacity - len)
            }
        }
        pub fn swap_remove(&mut self, index: usize) -> T {
            let len: usize = self.len();
            if index >= len { panic!("swap_remove index should be < len"); }
            unsafe {
                let p: *mut T = self.as_mut_ptr();
                let value: T = ::std::ptr::read(p.add(index));
                ::std::ptr::copy(p.add(len - 1), p.add(index), 1);
                self.set_len(len - 1);
                value
            }
        }
        pub fn append(&mut self, other: &mut Vec<T>) {
            unsafe {
                let n: usize = other.len();
                let len: usize = self.len();
                self.reserve(n);
                ::std::ptr::copy_nonoverlapping(other.as_ptr(), self.as_mut_ptr().add(len), n);
                other.set_len(0);
                self.set_len(len + n);
            }
        }
        pub fn leak<'a>(self) -> &'a mut [T] {
            unsafe {
                let mut v: ::std::mem::ManuallyDrop<Vec<T>> = ::std::mem::ManuallyDrop::new(self);
                let len: usize = v.len();
                ::std::slice::from_raw_parts_mut(v.as_mut_ptr(), len)
            }
        }
        pub fn into_boxed_slice(mut self) -> Box<[T]> {
            unsafe {
                let len: usize = self.len();
                let mut v: ::std::mem::ManuallyDrop<Vec<T>> = ::std::mem::ManuallyDrop::new(Vec::with_capacity(len));
                v.append(&mut self);
                Box::from_raw(::std::ptr::slice_from_raw_parts_mut(v.as_mut_ptr(), len))
            }
        }
    }
    impl<T: Clone> Vec<T> {
        pub fn extend_from_slice(&mut self, other: &[T]) {
            if ::std::intrinsics::is_copy::<T>() {
                unsafe {
                    let (n, len): (usize, usize) = (other.len(), self.len());
                    self.reserve(n);
                    ::std::ptr::copy_nonoverlapping(other.as_ptr(), self.as_mut_ptr().add(len), n);
                    self.set_len(len + n);
                }
            } else {
                self.reserve(other.len());
                for x in other { self.push(x.clone()); }
            }
        }
        pub fn resize(&mut self, new_len: usize, value: T) {
            let len: usize = self.len();
            if new_len <= len { self.truncate(new_len); } else {
                self.reserve(new_len - len);
                while self.len() + 1 < new_len { self.push(value.clone()); }
                self.push(value);
            }
        }
    }

    impl<T: Clone> Vec<T> {
        pub fn extend_from_within<R: ::std::slice::SliceRange>(&mut self, src: R) {
            let (mut start, end): (usize, usize) = src.ends_in_slice(self.len());
            if start > end { panic!("slice index starts after its end"); }
            if end > self.len() { panic!("range end index out of range for slice"); }
            self.reserve(end - start);
            while start < end {
                let x: T = self[start].clone();
                self.push(x);
                start += 1;
            }
        }
    }
    impl<T, const N: usize> Vec<[T; N]> {
        pub fn into_flattened(self) -> Vec<T> {
            let (p, len, capacity): (*mut [T; N], usize, usize) = self.into_raw_parts();
            let capacity: usize = if ::std::mem::size_of::<T>() == 0 { usize::MAX } else { capacity * N };
            unsafe { Vec::from_raw_parts(p as *mut T, len * N, capacity) }
        }
    }

    pub struct ExtractIf<'a, T, F> { vec: &'a mut Vec<T>, idx: usize, end: usize, del: usize, old_len: usize, pred: F }
    impl<'a, T, F: FnMut(&mut T) -> bool> Iterator for ExtractIf<'a, T, F> {
        type Item = T;
        fn next(&mut self) -> Option<T> {
            while self.idx < self.end {
                let i: usize = self.idx;
                let cur: *mut T = unsafe { self.vec.as_mut_ptr().add(i) };
                let drained: bool = (self.pred)(unsafe { &mut *cur });
                self.idx += 1;
                if drained {
                    self.del += 1;
                    return Some(unsafe { ::std::ptr::read(cur) });
                } else if self.del > 0 {
                    unsafe {
                        let hole: *mut T = self.vec.as_mut_ptr().add(i - self.del);
                        ::std::ptr::copy_nonoverlapping(cur as *const T, hole, 1);
                    }
                }
            }
            None
        }
        fn size_hint(&self) -> (usize, Option<usize>) { (0, Some(self.end - self.idx)) }
    }
    impl<'a, T, F> Drop for ExtractIf<'a, T, F> {
        fn drop(&mut self) {
            unsafe {
                if self.del > 0 {
                    let from: *const T = self.vec.as_ptr().add(self.idx);
                    ::std::ptr::copy(from, self.vec.as_mut_ptr().add(self.idx - self.del), self.old_len - self.idx);
                }
                self.vec.set_len(self.old_len - self.del);
            }
        }
    }

    impl<T> Default for Vec<T> { fn default() -> Vec<T> { Vec::new() } }
}
"#

/-- The methods of all integers, for the type `INT` of `BITS` bits and `SIZE` bytes. -/
def integer_source : String := r#"
        pub fn checked_add(self, rhs: INT) -> Option<INT> {
            if ::std::intrinsics::add_overflows(self, rhs) { None } else { Some(self + rhs) }
        }
        pub fn checked_sub(self, rhs: INT) -> Option<INT> {
            if ::std::intrinsics::sub_overflows(self, rhs) { None } else { Some(self - rhs) }
        }
        pub fn checked_mul(self, rhs: INT) -> Option<INT> {
            if ::std::intrinsics::mul_overflows(self, rhs) { None } else { Some(self * rhs) }
        }
        pub fn checked_div(self, rhs: INT) -> Option<INT> {
            if rhs == 0 || (INT::MIN != 0 && self == INT::MIN && rhs == !0) { None } else { Some(self / rhs) }
        }
        pub fn checked_rem(self, rhs: INT) -> Option<INT> {
            if rhs == 0 || (INT::MIN != 0 && self == INT::MIN && rhs == !0) { None } else { Some(self % rhs) }
        }
        pub fn checked_neg(self) -> Option<INT> { (0 as INT).checked_sub(self) }
        pub fn checked_shl(self, rhs: u32) -> Option<INT> { if rhs < BITS { Some(self << rhs) } else { None } }
        pub fn checked_shr(self, rhs: u32) -> Option<INT> { if rhs < BITS { Some(self >> rhs) } else { None } }
        pub fn overflowing_add(self, rhs: INT) -> (INT, bool) {
            (self.wrapping_add(rhs), ::std::intrinsics::add_overflows(self, rhs))
        }
        pub fn overflowing_sub(self, rhs: INT) -> (INT, bool) {
            (self.wrapping_sub(rhs), ::std::intrinsics::sub_overflows(self, rhs))
        }
        pub fn overflowing_mul(self, rhs: INT) -> (INT, bool) {
            (self.wrapping_mul(rhs), ::std::intrinsics::mul_overflows(self, rhs))
        }
        pub unsafe fn unchecked_add(self, rhs: INT) -> INT { unsafe { self.checked_add(rhs).unwrap_unchecked() } }
        pub unsafe fn unchecked_sub(self, rhs: INT) -> INT { unsafe { self.checked_sub(rhs).unwrap_unchecked() } }
        pub unsafe fn unchecked_mul(self, rhs: INT) -> INT { unsafe { self.checked_mul(rhs).unwrap_unchecked() } }
        pub fn wrapping_neg(self) -> INT { (0 as INT).wrapping_sub(self) }
        pub fn wrapping_shl(self, rhs: u32) -> INT { self << (rhs % BITS) }
        pub fn wrapping_shr(self, rhs: u32) -> INT { self >> (rhs % BITS) }
        pub fn rotate_right(self, n: u32) -> INT { self.rotate_left(BITS - n % BITS) }
        pub fn count_zeros(self) -> u32 { (!self).count_ones() }
        pub fn leading_ones(self) -> u32 { (!self).leading_zeros() }
        pub fn trailing_ones(self) -> u32 { (!self).trailing_zeros() }
        pub fn pow(self, mut exp: u32) -> INT {
            if exp == 0 { return 1; }
            let mut base: INT = self;
            let mut acc: INT = 1;
            while exp > 1 {
                if exp % 2 == 1 { acc *= base; }
                exp /= 2;
                base *= base;
            }
            acc * base
        }
        pub fn min(self, other: INT) -> INT { if other < self { other } else { self } }
        pub fn max(self, other: INT) -> INT { if other < self { self } else { other } }
        pub fn to_ne_bytes(self) -> [u8; SIZE] { unsafe { ::std::mem::transmute::<INT, [u8; SIZE]>(self) } }
        pub fn to_le_bytes(self) -> [u8; SIZE] { self.to_ne_bytes() }
        pub fn to_be_bytes(self) -> [u8; SIZE] { self.swap_bytes().to_ne_bytes() }
        pub fn from_ne_bytes(bytes: [u8; SIZE]) -> INT { unsafe { ::std::mem::transmute::<[u8; SIZE], INT>(bytes) } }
        pub fn from_le_bytes(bytes: [u8; SIZE]) -> INT { INT::from_ne_bytes(bytes) }
        pub fn from_be_bytes(bytes: [u8; SIZE]) -> INT { INT::from_ne_bytes(bytes).swap_bytes() }
        pub fn to_le(self) -> INT { self }
        pub fn to_be(self) -> INT { self.swap_bytes() }
        pub fn from_le(x: INT) -> INT { x }
        pub fn from_be(x: INT) -> INT { x.swap_bytes() }
"#

def unsigned_source : String := r#"
        pub fn saturating_add(self, rhs: INT) -> INT { self.checked_add(rhs).unwrap_or(INT::MAX) }
        pub fn saturating_sub(self, rhs: INT) -> INT { self.checked_sub(rhs).unwrap_or(0) }
        pub fn saturating_mul(self, rhs: INT) -> INT { self.checked_mul(rhs).unwrap_or(INT::MAX) }
        pub fn is_power_of_two(self) -> bool { self.count_ones() == 1 }
        pub fn next_power_of_two(self) -> INT {
            let mut p: INT = 1;
            while p < self { p *= 2; }
            p
        }
        pub fn div_ceil(self, rhs: INT) -> INT { if self % rhs == 0 { self / rhs } else { self / rhs + 1 } }
        pub fn next_multiple_of(self, rhs: INT) -> INT { if self % rhs == 0 { self } else { self + (rhs - self % rhs) } }
        pub fn abs_diff(self, other: INT) -> INT { if self < other { other - self } else { self - other } }
"#

/-- `UNSIGNED` is the type without a sign. -/
def signed_source : String := r#"
        pub fn saturating_add(self, rhs: INT) -> INT {
            self.checked_add(rhs).unwrap_or(if rhs < 0 { INT::MIN } else { INT::MAX })
        }
        pub fn saturating_sub(self, rhs: INT) -> INT {
            self.checked_sub(rhs).unwrap_or(if rhs < 0 { INT::MAX } else { INT::MIN })
        }
        pub fn saturating_mul(self, rhs: INT) -> INT {
            self.checked_mul(rhs).unwrap_or(if (self < 0) == (rhs < 0) { INT::MAX } else { INT::MIN })
        }
        pub fn abs(self) -> INT { if self < 0 { -self } else { self } }
        pub fn wrapping_abs(self) -> INT { if self < 0 { self.wrapping_neg() } else { self } }
        pub fn unsigned_abs(self) -> UNSIGNED { self.wrapping_abs() as UNSIGNED }
        pub fn signum(self) -> INT { if self < 0 { -1 } else if self == 0 { 0 } else { 1 } }
        pub fn is_positive(self) -> bool { self > 0 }
        pub fn is_negative(self) -> bool { self < 0 }
        pub fn abs_diff(self, other: INT) -> UNSIGNED {
            if self < other { (other as UNSIGNED).wrapping_sub(self as UNSIGNED) }
            else { (self as UNSIGNED).wrapping_sub(other as UNSIGNED) }
        }
        pub fn rem_euclid(self, rhs: INT) -> INT {
            let r: INT = self % rhs;
            if r < 0 { r.wrapping_add(rhs.wrapping_abs()) } else { r }
        }
"#

/-! ## Atomics

A program has one thread, so an atomic access is an access through an `UnsafeCell`, and
its ordering does nothing but refuse what makes no sense. The module is only there for a
program that has the name `atomic`. -/

def atomic_source : String := r#"
        pub fn new(v: VALUE) -> NAME { ATOMIC { v: ::std::cell::UnsafeCell::new(v) } }
        pub unsafe fn from_ptr<'a>(ptr: *mut VALUE) -> &'a NAME { unsafe { &*(ptr as *const NAME) } }
        pub fn as_ptr(&self) -> *mut VALUE { self.v.get() }
        pub fn get_mut(&mut self) -> &mut VALUE { self.v.get_mut() }
        pub fn into_inner(self) -> VALUE { self.v.into_inner() }
        pub fn load(&self, order: Ordering) -> VALUE {
            match order {
                Ordering::Release => panic!("there is no such thing as a release load"),
                Ordering::AcqRel => panic!("there is no such thing as an acquire-release load"),
                _ => unsafe { ::std::ptr::read(self.v.get()) },
            }
        }
        pub fn store(&self, val: VALUE, order: Ordering) {
            match order {
                Ordering::Acquire => panic!("there is no such thing as an acquire store"),
                Ordering::AcqRel => panic!("there is no such thing as an acquire-release store"),
                _ => unsafe { ::std::ptr::write(self.v.get(), val) },
            }
        }
        pub fn swap(&self, val: VALUE, order: Ordering) -> VALUE { unsafe { ::std::ptr::replace(self.v.get(), val) } }
        pub fn compare_exchange(&self, current: VALUE, new: VALUE, success: Ordering, failure: Ordering) -> Result<VALUE, VALUE> {
            match failure {
                Ordering::Release => panic!("there is no such thing as a release failure ordering"),
                Ordering::AcqRel => panic!("there is no such thing as an acquire-release failure ordering"),
                _ => {}
            }
            let old: VALUE = unsafe { ::std::ptr::read(self.v.get()) };
            if old == current { unsafe { ::std::ptr::write(self.v.get(), new); } Ok(old) } else { Err(old) }
        }
        pub fn compare_exchange_weak(&self, current: VALUE, new: VALUE, success: Ordering, failure: Ordering) -> Result<VALUE, VALUE> {
            self.compare_exchange(current, new, success, failure)
        }
        pub fn fetch_update<F: FnMut(VALUE) -> Option<VALUE>>(&self, set: Ordering, fetch: Ordering, mut f: F) -> Result<VALUE, VALUE> {
            let old: VALUE = self.load(fetch);
            match f(old) {
                Some(new) => { self.swap(new, set); Ok(old) }
                None => Err(old),
            }
        }
"#

def atomic_items : String :=
  let fetch := fun (value : String) (name body : String) =>
    s!"pub fn fetch_{name}(&self, val: {value}, order: Ordering) -> {value} \{ unsafe \{ let p: *mut {value} = self.v.get(); " ++
      s!"let old: {value} = ::std::ptr::read(p); ::std::ptr::write(p, {body}); old } }"
  let tagged := fun (name body : String) =>
    s!"pub fn fetch_{name}(&self, val: usize, order: Ordering) -> *mut T \{ unsafe \{ let p: *mut *mut T = self.v.get(); " ++
      s!"let old: *mut T = ::std::ptr::read(p); ::std::ptr::write(p, {body}); old } }"
  let logic := [("and", "old & val"), ("nand", "!(old & val)"), ("or", "old | val"), ("xor", "old ^ val")]
  let numbers := [("add", "old.wrapping_add(val)"), ("sub", "old.wrapping_sub(val)"), ("max", "old.max(val)"), ("min", "old.min(val)")]
  let item := fun (head bounds value : String) (more : String) =>
    let name := if bounds.isEmpty then head else head ++ "<T>"
    let methods := (((atomic_source.replace "ATOMIC" head).replace "NAME" name).replace "VALUE" value) ++ more
    s!"pub struct {name} \{ v: ::std::cell::UnsafeCell<{value}> } impl{bounds} {name} \{ {methods} }"
  let integers := int_types.filterMap fun (name, _) =>
    let head := if name.startsWith "u" then "AtomicU" else "AtomicI"
    if name.endsWith "128" then none
    else some (item (head ++ (name.drop 1).toString) "" name (" ".intercalate ((logic ++ numbers).map fun (n, b) => fetch name n b)))
  "mod sync { mod atomic { #[derive(Clone, Copy, PartialEq, Eq, Debug)] pub enum Ordering { Relaxed, Release, Acquire, AcqRel, SeqCst } " ++
    "pub fn fence(order: Ordering) { match order { Ordering::Relaxed => panic!(\"there is no such thing as a relaxed fence\"), _ => {} } } " ++
    "pub fn compiler_fence(order: Ordering) { match order { Ordering::Relaxed => panic!(\"there is no such thing as a relaxed compiler fence\"), _ => {} } } " ++
    item "AtomicBool" "" "bool" (" ".intercalate (logic.map fun (n, b) => fetch "bool" n b) ++
      " pub fn fetch_not(&self, order: Ordering) -> bool { self.fetch_xor(true, order) }") ++
    item "AtomicPtr" "<T>" "*mut T" (" ".intercalate ((logic.filter (·.1 != "nand")).map fun (n, b) => tagged n s!"old.map_addr(|old| {b})") ++
      " ".intercalate ([("ptr_add", "old.wrapping_add(val)"), ("ptr_sub", "old.wrapping_sub(val)"),
        ("byte_add", "old.wrapping_byte_add(val)"), ("byte_sub", "old.wrapping_byte_sub(val)")].map fun (n, b) => tagged n b)) ++ String.join integers ++ "} }"

/-- `PartialOrd` and `Ord` for a type with a `<` of its own. -/
def ordered_source : String := r#"    impl ::std::cmp::PartialOrd for INT {
        fn partial_cmp(&self, other: &INT) -> Option<::std::cmp::Ordering> { Some(::std::cmp::Ord::cmp(self, other)) }
        fn lt(&self, other: &INT) -> bool { *self < *other }
        fn le(&self, other: &INT) -> bool { *self <= *other }
        fn gt(&self, other: &INT) -> bool { *self > *other }
        fn ge(&self, other: &INT) -> bool { *self >= *other }
    }
    impl ::std::cmp::Ord for INT {
        fn cmp(&self, other: &INT) -> ::std::cmp::Ordering {
            if *self < *other { ::std::cmp::Ordering::Less }
            else if *self == *other { ::std::cmp::Ordering::Equal }
            else { ::std::cmp::Ordering::Greater }
        }
    }
"#

def step_source : String := r#"impl ::std::cmp::PartialEq for INT { fn eq(&self, other: &INT) -> bool { *self == *other } }
    impl ::std::cmp::Eq for INT {}
ORDERED    impl ::std::iter::Step for INT {
        fn forward(start: INT, count: usize) -> INT { start + count as INT }
        fn backward(start: INT, count: usize) -> INT { start - count as INT }
        fn steps_between(start: INT, end: INT) -> usize { (end as usize).wrapping_sub(start as usize) }
    } "#

/-- `impl PartialEq` and `impl Eq` for the types that are neither numbers nor in the source above. -/
def compared_items : String :=
  let ordered := fun (params : List String) (bound type partly whole : String) =>
    let head := fun (tr : String) =>
      let bounds := fun p => if p.startsWith "const" then p else s!"{p}: {tr}{bound}"
      (if params.isEmpty then "impl " else "impl<" ++ ", ".intercalate (params.map bounds) ++ "> ") ++ s!"{tr} for {type}"
    s!"    {head "PartialOrd"} \{ fn partial_cmp(&self, other: &{type}) -> Option<::std::cmp::Ordering> \{ {partly} } }\n" ++
      s!"    {head "Ord"} \{ fn cmp(&self, other: &{type}) -> ::std::cmp::Ordering \{ {whole} } }\n"
  let item := fun (params : List String) (bound type test other : String) =>
    let impl := fun (tr : String) =>
      let bounds := fun p => if p.startsWith "const" then p else
        p ++ (if bound == "" then ": ?Sized" else s!": {tr}{bound}")
      (if params.isEmpty then "impl " else "impl<" ++ ", ".intercalate (params.map bounds) ++ "> ") ++ s!"{tr} for {type} "
    let ne := if other == "" then "" else s!"fn ne(&self, other: &{type}) -> bool \{ {other} }"
    s!"    {impl "PartialEq"}\{ fn eq(&self, other: &{type}) -> bool \{ {test} } {ne} }\n    {impl "Eq"}\{}\n"
  let whole := fun params bound type => item params bound type "*self == *other" "*self != *other"
  let sized := " + ::std::marker::Sized"
  let unsized := " + ?Sized"
  let tuples := (List.range 12).map fun n =>
    let all := fun (f : Nat → String) => (List.range (n + 1)).map f
    item (all (s!"A{·}")) sized ("(" ++ String.join (all (s!"A{·}, ")) ++ ")") (" && ".intercalate (all fun i => s!"self.{i} == other.{i}"))
      (" || ".intercalate (all fun i => s!"self.{i} != other.{i}"))
  let slices := fun params type => ordered params sized type "::std::cmp::order_slices_partly(self, other)" "::std::cmp::order_slices(self, other)"
  let behind := fun type => ordered ["T"] unsized type "(**self).partial_cmp(&**other)" "(**self).cmp(&**other)"
  let ordered_tuples := (List.range 12).map fun n =>
    let all := fun (f : Nat → String) => (List.range (n + 1)).map f
    -- The first members that are not equal decide.
    let chain := fun (call equal : String) => (List.range n).foldr (fun i rest =>
      s!"match self.{i}.{call}(&other.{i}) \{ {equal} => {rest}, o => o }") s!"self.{n}.{call}(&other.{n})"
    ordered (all (s!"A{·}")) sized ("(" ++ String.join (all (s!"A{·}, ")) ++ ")")
      (chain "partial_cmp" "Some(::std::cmp::Ordering::Equal)") (chain "cmp" "::std::cmp::Ordering::Equal")
  let bytes := fun call => s!"::std::cmp::{call}(self.as_bytes(), other.as_bytes())"
  String.join ([
    ordered_source.replace "INT" "bool", ordered_source.replace "INT" "char",
    ordered [] "" "()" "Some(::std::cmp::Ordering::Equal)" "::std::cmp::Ordering::Equal",
    ordered [] "" "str" (bytes "order_slices_partly") (bytes "order_slices"),
    ordered [] "" "String" (bytes "order_slices_partly") (bytes "order_slices"),
    slices ["T"] "[T]", slices ["T", "const N: usize"] "[T; N]", slices ["T"] "Vec<T>",
    behind "&T", behind "&mut T", behind "Box<T>", behind "::std::rc::Rc<T>",
    whole [] "" "bool", whole [] "" "char", item [] "" "()" "true" "", whole [] "" "str", whole [] "" "String",
    item [] "" "::std::alloc::Layout" "self.size() == other.size() && self.align() == other.align()" "",
    whole ["T"] sized "[T]", whole ["T", "const N: usize"] sized "[T; N]", whole ["T"] sized "Vec<T>",
    whole ["T"] unsized "&T", whole ["T"] unsized "&mut T", whole ["T"] unsized "Box<T>",
    whole ["T"] unsized "::std::rc::Rc<T>",
    item ["T"] unsized "::std::mem::ManuallyDrop<T>" "**self == **other" "",
    item ["T"] " + Copy" "::std::cell::Cell<T>" "self.get() == other.get()" "",
    item ["T"] unsized "::std::cell::RefCell<T>" "*self.borrow() == *other.borrow()" "",
    whole ["T"] "" "*const T", whole ["T"] "" "*mut T", whole ["T"] "" "::std::ptr::NonNull<T>",
    item ["T"] "" "::std::marker::PhantomData<T>" "true" ""] ++ tuples ++ ordered_tuples)

/-- The items of the library, with the table of symbols that has their names. -/
def prelude_items (tab : Symtab) : Symtab × List Item :=
  let atomics := if (symbol tab "atomic").isSome then atomic_items else ""
  let integers := int_types.map fun (name, _) =>
    let digits := (name.drop 1).toString
    let bits := digits.toNat?.getD 64
    let methods := integer_source ++ if name.startsWith "i" then signed_source else unsigned_source
    let words := [("UNSIGNED", "u" ++ digits), ("INT", name), ("BITS", s!"{bits}"), ("SIZE", s!"{bits / 8}")]
    s!"mod {name} \{ impl {name} \{" ++ words.foldl (fun text (a, b) => text.replace a b) methods ++ "} " ++
      (step_source.replace "ORDERED" ordered_source).replace "INT" name ++ "}"
  (parse_text tab (source_chars (bytes_of_string (prelude_source.replace "COMPARED" compared_items ++ String.join integers ++ atomics)))).getD (tab, [])

end RustLight
