import RustLight.Semantics.Run

/-! Every operator on every integer type, on values around the limits. The Rust
program that `check.py` compares with is generated from the same lists. -/

namespace RustLight.Tests.Integers
open RustSource

private def types : List IntTy := [.U8, .U16, .U32, .U64, .U128, .Usize, .I8, .I16, .I32, .I64, .I128, .Isize]

private def binary : List (String × Bop) :=
  [("+", .OpAdd), ("-", .OpSub), ("*", .OpMul), ("/", .OpDiv), ("%", .OpRem), ("&", .OpBitAnd), ("|", .OpBitOr),
   ("^", .OpBitXor), ("==", .OpEq), ("!=", .OpNe), ("<", .OpLt), (">", .OpGt), ("<=", .OpLe), (">=", .OpGe)]

/-- The limits and their neighbours, small numbers, and a pattern of bits -/
def values (t : IntTy) : List Int :=
  let w := width t
  let all := [low_int t, low_int t + 1, 0, 1, 2, 7, 2 ^ (w / 2), (high_int t - 1) / 3, high_int t - 1, high_int t]
  (if signed_ty t then [-7, -2, -1] else []) ++ all

private def counts (w : Nat) (u : IntTy) : List Int :=
  ([-1, 0, 1, 3, w - 1, w, w + 1] : List Int).filter (in_range u)

private def line (op : String) (args : List (IntTy × Int)) (r : Outcome Val) : String :=
  let shown := args.map fun a => s!"{int_name a.1} {a.2}"
  let result := match r with
    | .ResVal v => show_val (fun _ => "") v
    | .ResPanic r => s!"panic {show_reason r}"
    | _ => "stuck"
  "\t".intercalate ("integers" :: op :: shown ++ [result])

def lines : List String := types.flatMap fun t =>
  let vs := values t
  (vs.flatMap fun a => vs.flatMap fun b => binary.map fun (s, op) =>
    line s [(t, a), (t, b)] (eval_bop op (.VInt t a) (.VInt t b))) ++
  (types.flatMap fun u => vs.flatMap fun a => (counts (width t) u).flatMap fun b =>
    [("<<", Bop.OpShl), (">>", .OpShr)].map fun (s, op) =>
      line s [(t, a), (u, b)] (eval_bop op (.VInt t a) (.VInt u b))) ++
  (vs.map fun a => line "!" [(t, a)] (eval_uop .OpNot (.VInt t a))) ++
  (if signed_ty t then vs.map fun a => line "neg" [(t, a)] (eval_uop .OpNeg (.VInt t a)) else []) ++
  (types.flatMap fun u => vs.map fun a => line s!"as {int_name u}" [(t, a)] (eval_cast u (.VInt t a)))

end RustLight.Tests.Integers
