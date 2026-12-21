use isabelle_exported::Bytes::{List, lapp, llen, lread, lwrite};
use num_bigint::BigInt;

fn materialize<T: Clone>(mut xs: List<T>) -> Vec<T> {
    let mut r = Vec::new();
    while let Some(x) = xs.pop() {
        r.push(x)
    }
    r
}
fn check<T: Clone + Eq + std::fmt::Debug>(xs: List<T>, expected: &[T]) {
    assert_eq!(llen(xs.clone()), BigInt::from(expected.len()));
    assert_eq!(materialize(xs.clone()), expected);
    for (i, x) in expected.iter().enumerate() {
        assert_eq!(lread(xs.clone(), i.into()), *x);
    }
}
#[test]
fn block_boundaries_and_persistence() {
    let mut xs = List::nil();
    let mut ys = Vec::new();
    for i in 0u32..300 {
        let previous = xs.clone();
        xs = lapp(xs, List::cons(i, List::nil()));
        check(previous, &ys);
        ys.push(i);
        check(xs.clone(), &ys);
        let updated = lwrite(xs.clone(), (i / 2).into(), 9999);
        let mut model = ys.clone();
        model[i as usize / 2] = 9999;
        check(updated, &model);
        check(lwrite(xs.clone(), (i + 1).into(), 0), &ys);
        check(lwrite(xs.clone(), BigInt::from(1u8) << 99, 0), &ys);
        check(xs.clone(), &ys);
    }
    let old = xs.clone();
    for _ in 0..173 {
        xs.pop();
    }
    let mut middle = ys[173..].to_vec();
    check(xs.clone(), &middle);
    let prefix = List::cons(888, xs.clone());
    check(prefix.clone(), &[&[888][..], &middle].concat());
    let x = lwrite(xs.clone(), 9.into(), 777);
    middle[9] = 777;
    check(x.clone(), &middle);
    check(lapp(x, xs), &[middle.as_slice(), &ys[173..]].concat());
    check(old, &ys);
}
#[test]
fn byte_views_and_slices() {
    let bytes: Vec<u8> = (0..=255).collect();
    let original = List::from_source(&bytes);
    let mut xs = original.clone();
    for n in 0..=256 {
        check(xs.clone(), &bytes[n..]);
        let joined = lapp(xs.clone(), List::literal(b"xy"));
        check(joined, &[&bytes[n..], b"xy"].concat());
        let mut model = bytes[n..].to_vec();
        if !model.is_empty() {
            model[0] = 251;
        }
        check(lwrite(xs.clone(), 0.into(), 251), &model);
        xs.pop();
    }
    check(original, &bytes);
}

#[test]
fn length_of_exhausted_block_backed_text() {
    let s = lapp(List::literal(b"some_prefix"), List::literal(b"_and_text"));
    assert_eq!(isabelle_exported::Bytes::text_length(s.clone()), 20.into());
    let mut tail = s;
    while tail.pop().is_some() {}
    assert_eq!(tail.as_slice(), Some(&[][..]));
    assert_eq!(isabelle_exported::Bytes::text_length(tail), 0.into());
}

#[test]
fn prefix_suffix_and_persistent_append() {
    use isabelle_exported::Bytes::{ldrop, ltake};
    let expected: Vec<u8> = (0..=255).collect();
    let linked = expected
        .iter()
        .rev()
        .fold(List::nil(), |p, &v| List::cons(v, p));
    let blocked = lapp(linked.clone(), List::cons(0, List::nil()));
    for source in [linked, List::from_source(&expected), blocked] {
        let data = materialize(source.clone());
        for start in [0usize, 1, 63, 64, 65, 191, 255, 256, 257, 300] {
            let rest = ldrop(start.into(), source.clone());
            let suffix = &data[start.min(data.len())..];
            check(rest.clone(), suffix);
            for len in [0usize, 1, 2, 63, 64, 65, 127, 129, 255, 256, 300] {
                let prefix = ltake(len.into(), rest.clone());
                let slice = &suffix[..len.min(suffix.len())];
                check(prefix.clone(), slice);
                let joined = lapp(prefix.clone(), List::cons(227, List::nil()));
                check(joined, &[slice, &[227u8]].concat());
                check(prefix, slice);
            }
            check(source.clone(), &data);
        }
        let huge = BigInt::from(1) << 90usize;
        check(ltake(huge.clone(), source.clone()), &data);
        check(ldrop(huge, source), &[]);
    }
}
