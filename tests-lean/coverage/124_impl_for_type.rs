// 124. Traits / Implementation / Impl for Type: impl Shape for Sq { fn area(&self) -> i32 { .. } }

trait Area {
    fn area(x: &Self) -> i32;
}

struct Sq(i32);
struct Pair<T>(T, T);

impl Area for Sq {
    fn area(x: &Sq) -> i32 {
        x.0 * x.0
    }
}

impl Area for (i32, i32) {
    fn area(x: &(i32, i32)) -> i32 {
        x.0 * x.1
    }
}

impl<T: Area> Area for Pair<T> {
    fn area(x: &Pair<T>) -> i32 {
        <T as Area>::area(&x.0) + <T as Area>::area(&x.1)
    }
}

pub fn case_types() -> i32 {
    <Sq as Area>::area(&Sq(3)) * 100 + <(i32, i32) as Area>::area(&(2, 5))
}

pub fn case_generic() -> i32 {
    let p = Pair(Pair(Sq(1), Sq(2)), Pair(Sq(3), Sq(4)));
    <Pair<Pair<Sq>> as Area>::area(&p)
}
