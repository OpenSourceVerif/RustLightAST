pub fn case_abs_neg()->bool {
    match Int::abs_int(Int::Int::Neg(Arith::Num::One)) {
        Int::Int::Pos(Arith::Num::One) => true, _=>false
    }
}
pub fn case_abs_zero()->bool {
    match Int::abs_int(Int::Int::ZeroInta) { Int::Int::ZeroInta=>true, _=>false }
}
pub fn case_adjust_div()->bool {
    match Parity::adjust_div((Int::Int::ZeroInta,Int::Int::Pos(Arith::Num::One))) {
        Int::Int::Pos(Arith::Num::One)=>true, _=>false
    }
}
