theory RL_Ops
  imports RL_Types
begin

datatype lit =
    LUnit | LBool bool | LInt int "int_ty option" | LChar nat | LByte byte
  | LStr "byte list" | LByteStr "byte list"

datatype uop = OpNeg | OpNot | OpDeref
datatype bop =
    OpAdd | OpSub | OpMul | OpDiv | OpRem
  | OpBitAnd | OpBitOr | OpBitXor | OpShl | OpShr
  | OpEq | OpNe | OpLt | OpLe | OpGt | OpGe | OpAnd | OpOr

datatype range_k = HalfOpen | Closed

definition compound_operator :: "bop \<Rightarrow> bool" where
  "compound_operator op = (op \<in> {OpAdd, OpSub, OpMul, OpDiv, OpRem,
    OpBitAnd, OpBitOr, OpBitXor, OpShl, OpShr})"

end
