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
