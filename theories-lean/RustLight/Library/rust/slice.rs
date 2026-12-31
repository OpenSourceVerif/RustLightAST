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
