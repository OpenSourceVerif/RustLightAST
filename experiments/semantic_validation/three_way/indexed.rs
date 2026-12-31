// Standard list operations over a persistent view. This code knows nothing
// about RustLight values, memory layout, evaluation, or observations.
use num_bigint::BigInt;

#[derive(Clone)]
struct Blocks<T> {
    data: Rc<Vec<Rc<Vec<Rc<T>>>>>,
    start: usize,
    end: usize,
}
const B: usize = 64;
impl<T> Blocks<T> {
    fn get(&self, i: usize) -> &T {
        self.data[i / B][i % B].as_ref()
    }
    fn push(&mut self, v: T) {
        let blocks = Rc::make_mut(&mut self.data);
        if self.end % B == 0 {
            blocks.push(Rc::new(Vec::with_capacity(B)));
        }
        Rc::make_mut(blocks.last_mut().unwrap()).push(Rc::new(v));
        self.end += 1;
    }
}
fn blocks<T: Clone>(mut xs: List<T>) -> Blocks<T> {
    if let Repr::Blocks(q) = &xs.0 {
        return q.clone();
    }
    let mut q = Blocks {
        data: Rc::new(Vec::new()),
        start: 0,
        end: 0,
    };
    while let Some(x) = xs.pop() {
        q.push(x)
    }
    q
}
pub fn llen<T>(xs: List<T>) -> BigInt {
    let mut p = &xs;
    let mut n = 0usize;
    loop {
        match &p.0 {
            Repr::Nil => return n.into(),
            Repr::View(_, r, _) => return (n + r.len()).into(),
            Repr::Blocks(q) => return (n + q.end - q.start).into(),
            Repr::Cons(a) => {
                n += 1;
                p = &a.1;
            }
        }
    }
}
pub fn lread<T: Clone>(xs: List<T>, i: BigInt) -> T {
    let mut p = &xs;
    let mut i = usize::try_from(i).expect("invalid list index");
    loop {
        match &p.0 {
            Repr::Nil => panic!("undefined nth"),
            Repr::View(buf, r, f) => {
                assert!(i < r.len());
                return f(buf.bytes()[r.start + i]);
            }
            Repr::Blocks(q) => {
                assert!(i < q.end - q.start);
                return q.get(q.start + i).clone();
            }
            Repr::Cons(a) => {
                if i == 0 {
                    return a.0.clone();
                }
                i -= 1;
                p = &a.1;
            }
        }
    }
}
pub fn lwrite<T: Clone>(xs: List<T>, i: BigInt, x: T) -> List<T> {
    let Ok(i) = usize::try_from(i) else { return xs };
    let mut q = blocks(xs);
    if i < q.end - q.start {
        let j = q.start + i;
        let b = &mut Rc::make_mut(&mut q.data)[j / B];
        Rc::make_mut(b)[j % B] = Rc::new(x);
    }
    List(Repr::Blocks(q))
}
pub fn lapp<T: Clone>(xs: List<T>, mut ys: List<T>) -> List<T> {
    if matches!(xs.0, Repr::Nil) {
        return ys;
    }
    if matches!(ys.0, Repr::Nil) {
        return xs;
    }
    // Keep the ordinary constant-time cons when prepending short prefixes.
    if !matches!(xs.0, Repr::Blocks(_)) && llen(xs.clone()) < BigInt::from(8) {
        let mut xs = xs;
        let mut tmp = Vec::new();
        while let Some(x) = xs.pop() {
            tmp.push(x)
        }
        for x in tmp.into_iter().rev() {
            ys = List::cons(x, ys)
        }
        return ys;
    }
    let mut q = blocks(xs);
    while let Some(x) = ys.pop() {
        q.push(x)
    }
    List(Repr::Blocks(q))
}

// Return a persistent prefix. Truncate the final partial block as well as
// the directory so that a later append cannot expose a discarded suffix.
pub fn ltake<T: Clone>(n: BigInt, mut xs: List<T>) -> List<T> {
    let Ok(n) = usize::try_from(n) else { return xs };
    if n == 0 {
        return List::nil();
    }
    match &mut xs.0 {
        Repr::Blocks(q) => {
            if n < q.end - q.start {
                q.end = q.start + n;
                let data = Rc::make_mut(&mut q.data);
                data.truncate(q.end.div_ceil(B));
                let final_len = q.end % B;
                if final_len != 0 {
                    Rc::make_mut(data.last_mut().unwrap()).truncate(final_len);
                }
            }
            xs
        }
        Repr::View(_, range, _) => {
            if n < range.len() {
                range.end = range.start + n;
            }
            xs
        }
        _ => {
            let mut prefix = Vec::new();
            for _ in 0..n {
                let Some(x) = xs.pop() else { break };
                prefix.push(x);
            }
            prefix
                .into_iter()
                .rev()
                .fold(List::nil(), |ys, x| List::cons(x, ys))
        }
    }
}
pub fn ldrop<T: Clone>(n: BigInt, mut xs: List<T>) -> List<T> {
    let Ok(mut n) = usize::try_from(n) else {
        return List::nil();
    };
    while n > 0 {
        match &mut xs.0 {
            Repr::Blocks(q) => {
                q.start += n.min(q.end - q.start);
                break;
            }
            Repr::View(_, range, _) => {
                range.start += n.min(range.len());
                break;
            }
            _ => {
                if xs.pop().is_none() {
                    break;
                }
            }
        }
        n -= 1;
    }
    xs
}
