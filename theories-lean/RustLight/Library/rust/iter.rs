// The bodies here are typed for the types of a call, see `CheckInstance.typed_directly`.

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
