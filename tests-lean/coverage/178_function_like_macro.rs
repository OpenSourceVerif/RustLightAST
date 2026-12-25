// 178. Macros / Procedural Macro / Function-Like Macro: sql!(SELECT * FROM t)
// with: proc-macro support/178_macros.rs

pub fn case_count_tokens() -> usize {
    macros::count!(SELECT * FROM t)
}
