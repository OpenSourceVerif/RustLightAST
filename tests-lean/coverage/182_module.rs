// 182. Module & Global / Module / Module Definition: mod geometry { pub fn area() {} }, mod utils; (a file module)

mod geometry {
    pub fn area(x: i32) -> i32 {
        x * side()
    }
    fn side() -> i32 {
        3
    }
    pub mod solid {
        pub fn volume() -> i32 {
            8
        }
    }
}

pub fn case_inline() -> i32 {
    geometry::area(2) * 10 + geometry::solid::volume()
}
