impl Zero for Nat {
    fn zero () -> Self { Nat::ZeroNata }
}

#[derive(Clone)]
pub enum Nat {
    ZeroNata,
    Suc (Box<Nat>)
}

impl Equal for Nat {
    fn equal (x0: Nat, x1: Nat) -> bool {
        match (x0, x1) {
            (Nat::ZeroNata, Nat::Suc (_)) => false,
            (Nat::Suc (_), Nat::ZeroNata) => false,
            (Nat::Suc (p0), Nat::Suc (p1)) => {
                let x2 = *p0;
                let y2 = *p1;
                <Nat as Equal>::equal(x2.clone(), y2.clone())
            },
            (Nat::ZeroNata, Nat::ZeroNata) => true,
            _ => panic!("non-exhaustive match")
        }
    }
}

pub trait Equal {
    fn equal (x0: Self, x1: Self) -> bool where Self: Sized;
}

impl One for Nat {
    fn one () -> Nat {
        Nat::Suc (Box::new(Nat::ZeroNata))
    }
}

pub trait One {
    fn one () -> Self where Self: Sized;
}

pub trait Zero {
    fn zero () -> Self where Self: Sized;
}

pub trait ZeroNeqOne : One + Zero {
    
}

impl<T : One + Zero> ZeroNeqOne for T {}

#[derive(Clone)]
pub enum Collapsed {
    Only
}

impl Equal for Collapsed {
    fn equal (x0: Collapsed, x1: Collapsed) -> bool {
        let (Collapsed::Only, Collapsed::Only) = (x0, x1);
        true
    }
}

impl One for Collapsed {
    fn one () -> Collapsed {
        Collapsed::Only
    }
}

impl Zero for Collapsed {
    fn zero () -> Collapsed {
        Collapsed::Only
    }
}

pub fn eq <A> (a: A, b: A) -> bool
where
    A : Clone + Equal + 'static
{
    <A as Equal>::equal(a.clone(), b.clone())
}

pub fn both <A> (x: A) -> bool
where
    A : Clone + One + Zero + Equal + 'static
{
    eq(x.clone(), <A as Zero>::zero()) && eq(x.clone(), <A as One>::one())
}

pub fn of_bool <A> (x0: bool) -> A
where
    A : Clone + ZeroNeqOne + 'static
{
    match x0 {
        true => <A as One>::one(),
        false => <A as Zero>::zero(),
        _ => panic!("non-exhaustive match")
    }
}

pub fn no_collision <A> (x: A) -> bool
where
    A : Clone + Equal + ZeroNeqOne + 'static
{
    ! eq(x.clone(), of_bool::<A>(false)) || ! eq(x.clone(), of_bool::<A>(true))
}

pub fn nat_check (x: Nat) -> bool {
    no_collision(x.clone())
}

pub fn weak_check (x: Collapsed) -> bool {
    both(x.clone())
}
