theory RL_Events
  imports RL_Values
begin

unbundle bit_operations_syntax

datatype 'a outcome = ResVal 'a | ResReturn rval | ResBreak | ResContinue | ResPanic | ResTimeout | ResStuck
type_synonym eval_res = "rval outcome"

fun int_width :: "int_ty \<Rightarrow> nat" where
  "int_width U8 = 8" | "int_width I8 = 8" | "int_width U16 = 16" | "int_width I16 = 16"
| "int_width U32 = 32" | "int_width I32 = 32" | "int_width U64 = 64" | "int_width I64 = 64"
| "int_width U128 = 128" | "int_width I128 = 128" | "int_width Usize = 64" | "int_width Isize = 64"

definition signed_ty :: "int_ty \<Rightarrow> bool" where "signed_ty t = (t \<in> {I8,I16,I32,I64,I128,Isize})"
definition low_int :: "int_ty \<Rightarrow> int" where
  "low_int t = (if signed_ty t then - (2 ^ (int_width t - 1)) else 0)"
definition high_int :: "int_ty \<Rightarrow> int" where "high_int t = low_int t + 2 ^ int_width t - 1"

definition checked_int :: "int_ty \<Rightarrow> int \<Rightarrow> eval_res" where
  "checked_int t x = (if low_int t \<le> x \<and> x \<le> high_int t then ResVal (VInt t x) else ResPanic)"

definition cast_int :: "int_ty \<Rightarrow> int \<Rightarrow> rval" where
  "cast_int t x = VInt t (if signed_ty t then signed_take_bit (int_width t - 1) x else take_bit (int_width t) x)"

definition trunc_quot :: "int \<Rightarrow> int \<Rightarrow> int" where
  "trunc_quot a b = sgn a * sgn b * (abs a div abs b)"

fun int_binop :: "bop \<Rightarrow> int_ty \<Rightarrow> int \<Rightarrow> int_ty \<Rightarrow> int \<Rightarrow> eval_res" where
  "int_binop op t a u b = (if op \<in> {OpShl,OpShr} then
      (if b < 0 \<or> int (int_width t) \<le> b then ResPanic
       else ResVal (cast_int t (if op = OpShl then push_bit (nat b) a else drop_bit (nat b) a)))
    else if t \<noteq> u then ResStuck else case op of
      OpAdd \<Rightarrow> checked_int t (a+b) | OpSub \<Rightarrow> checked_int t (a-b) | OpMul \<Rightarrow> checked_int t (a*b)
    | OpDiv \<Rightarrow> (if b = 0 then ResPanic else checked_int t (trunc_quot a b))
    | OpRem \<Rightarrow> (if b = 0 \<or> (signed_ty t \<and> a = low_int t \<and> b = -1) then ResPanic
                else checked_int t (a - trunc_quot a b * b))
    | OpEq \<Rightarrow> ResVal (VBool (a=b)) | OpNe \<Rightarrow> ResVal (VBool (a\<noteq>b))
    | OpLt \<Rightarrow> ResVal (VBool (a<b)) | OpLe \<Rightarrow> ResVal (VBool (a\<le>b))
    | OpGt \<Rightarrow> ResVal (VBool (b<a)) | OpGe \<Rightarrow> ResVal (VBool (b\<le>a))
    | OpBitAnd \<Rightarrow> ResVal (VInt t (a AND b)) | OpBitOr \<Rightarrow> ResVal (VInt t (a OR b))
    | OpBitXor \<Rightarrow> ResVal (VInt t (a XOR b)) | _ \<Rightarrow> ResStuck)"

fun structural_eq_value :: "rval \<Rightarrow> bool" where
  "structural_eq_value VUnit = True"
| "structural_eq_value (VInt _ _) = True"
| "structural_eq_value (VBool _) = True"
| "structural_eq_value (VTuple vs) = list_all structural_eq_value vs"
| "structural_eq_value _ = False"

fun eval_bop :: "bop \<Rightarrow> rval \<Rightarrow> rval \<Rightarrow> eval_res" where
  "eval_bop op (VInt t a) (VInt u b) = int_binop op t a u b"
| "eval_bop op (VBool a) (VBool b) = (case op of
      OpAnd \<Rightarrow> ResVal (VBool (a\<and>b)) | OpOr \<Rightarrow> ResVal (VBool (a\<or>b))
    | OpBitAnd \<Rightarrow> ResVal (VBool (a\<and>b)) | OpBitOr \<Rightarrow> ResVal (VBool (a\<or>b))
    | OpBitXor \<Rightarrow> ResVal (VBool (a\<noteq>b)) | OpEq \<Rightarrow> ResVal (VBool (a=b)) | OpNe \<Rightarrow> ResVal (VBool (a\<noteq>b))
    | OpLt \<Rightarrow> ResVal (VBool (\<not>a \<and> b)) | OpLe \<Rightarrow> ResVal (VBool (a\<longrightarrow>b))
    | OpGt \<Rightarrow> ResVal (VBool (a \<and> \<not>b)) | OpGe \<Rightarrow> ResVal (VBool (b\<longrightarrow>a)) | _ \<Rightarrow> ResStuck)"
| "eval_bop op VUnit VUnit = (if op = OpEq then ResVal (VBool True)
    else if op = OpNe then ResVal (VBool False) else ResStuck)"
| "eval_bop op (VTuple xs) (VTuple ys) =
    (if op \<in> {OpEq,OpNe} \<and> length xs = length ys \<and>
        list_all structural_eq_value xs \<and> list_all structural_eq_value ys
     then ResVal (VBool ((op = OpEq) = (xs = ys))) else ResStuck)"
| "eval_bop _ _ _ = ResStuck"

fun eval_uop :: "uop \<Rightarrow> rval \<Rightarrow> eval_res" where
  "eval_uop OpNeg (VInt t a) = (if signed_ty t then checked_int t (-a) else ResStuck)"
| "eval_uop OpNot (VInt t a) = ResVal (cast_int t (NOT a))"
| "eval_uop OpNot (VBool b) = ResVal (VBool (\<not>b))"
| "eval_uop _ _ = ResStuck"

definition literal_val :: "ty \<Rightarrow> lit \<Rightarrow> eval_res" where
  "literal_val t l = (case l of
    LInt x suffix \<Rightarrow> (case t of TyInt tag \<Rightarrow> checked_int tag x | _ \<Rightarrow> ResStuck)
  | LByte b \<Rightarrow> (if t = TyInt U8 then ResVal (VInt U8 (int (unat (byte_word b)))) else ResStuck)
  | LBool b \<Rightarrow> (if t = TyBool then ResVal (VBool b) else ResStuck)
  | LUnit \<Rightarrow> (case t of TyUnit \<Rightarrow> ResVal VUnit | TyPhantom _ \<Rightarrow> ResVal VUnit | _ \<Rightarrow> ResStuck)
  | LStr bytes \<Rightarrow> ResVal (VStr bytes) | LByteStr bs \<Rightarrow> ResVal (VStr bs) | _ \<Rightarrow> ResStuck)"

end
