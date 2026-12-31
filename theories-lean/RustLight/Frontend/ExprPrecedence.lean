import RustLight.Frontend.ParseTypes

/-! # Operators and their precedence: `theories/frontend/parser/Expr_Precedence.thy` -/

namespace RustLight

def write_operator : Bop → String × Nat
  | .OpOr => ("||", 2)
  | .OpAnd => ("&&", 3)
  | .OpEq => ("==", 4)
  | .OpNe => ("!=", 4)
  | .OpLt => ("<", 4)
  | .OpLe => ("<=", 4)
  | .OpGt => (">", 4)
  | .OpGe => (">=", 4)
  | .OpBitOr => ("|", 5)
  | .OpBitXor => ("^", 6)
  | .OpBitAnd => ("&", 7)
  | .OpShl => ("<<", 8)
  | .OpShr => (">>", 8)
  | .OpAdd => ("+", 9)
  | .OpSub => ("-", 9)
  | .OpMul => ("*", 10)
  | .OpDiv => ("/", 10)
  | .OpRem => ("%", 10)

def all_operators : List Bop :=
  [.OpOr, .OpAnd, .OpEq, .OpNe, .OpLt, .OpLe, .OpGt, .OpGe, .OpBitOr, .OpBitXor, .OpBitAnd,
   .OpShl, .OpShr, .OpAdd, .OpSub, .OpMul, .OpDiv, .OpRem]

def read_operator (s : String) : Option (Bop × Nat) :=
  (all_operators.map fun b => ((write_operator b).1, (b, (write_operator b).2))).lookup s

/-- An expression that ends a statement without a semicolon. -/
def block_expression : Expr → Bool
  | .mk k _ => match k with
    | .EBlock _ | .EIf _ _ _ | .EIfLet _ _ _ _ | .EIfLetChain _ _ _ | .EMatch _ _ | .ELoop _
    | .EWhile _ _ | .EUnsafe _ | .EConst _ | .EFor _ _ _ | .ELabeled _ _ => true
    | _ => false

/-- A range binds as an assignment does (Lean only). -/
def range_precedence : Nat := 1
def cast_precedence : Nat := 11
def unary_precedence : Nat := 12
def postfix_precedence : Nat := 13

end RustLight
