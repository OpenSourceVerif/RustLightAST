// 012. Types / Compound / Enum: enum E { A, B(i32), C { x: i32 } }
// part: discriminants

enum Color {
    Red = 3,
    Green,
    Blue = 10,
}

pub fn case_discriminant() -> i32 {
    Color::Red as i32 + Color::Green as i32 + Color::Blue as i32
}
