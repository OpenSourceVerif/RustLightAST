theory TV_Numeric
  imports RustLight_TV_Direct.TV_Resolve
begin

unbundle bit_operations_syntax

section \<open>Numeric interfaces of generated libraries\<close>

text \<open>Inputs are decoded payloads. External calls require an established
  binding to the corresponding library declaration, including macro expansion.
  We assume the standard signed arbitrary precision operations of num-bigint,
  including unbounded two's-complement bit operations. Allocation failure and
  capacity limits of the external library are outside this interface. No
  abstract payload is a RustLight Copy instance or a claim about its ownership.\<close>

datatype num_profile = Structural | Wrapped | Checked
datatype num_kind = NaturalK | IntegerK | IntK
datatype num_out = Number num_kind int | Numbers num_kind int int | Truth bool
type_synonym num_res = "num_out outcome"

definition bounded_int :: "int_ty \<Rightarrow> int \<Rightarrow> bool" where
  "bounded_int t x \<longleftrightarrow> low_int t \<le> x \<and> x \<le> high_int t"

fun numeric_input :: "num_profile \<Rightarrow> num_kind \<Rightarrow> int \<Rightarrow> bool" where
  "numeric_input Structural k x = (k = NaturalK \<and> x \<ge> 0)"
| "numeric_input Wrapped k x = (k \<noteq> NaturalK \<or> x \<ge> 0)"
| "numeric_input Checked k x = bounded_int (if k = NaturalK then U128 else I128) x"

fun project_machine :: "num_kind \<Rightarrow> int_ty \<Rightarrow> eval_res \<Rightarrow> num_res" where
  "project_machine k t (ResVal (VInt u x)) =
     (if u = t then ResVal (Number k x) else ResStuck)"
| "project_machine k t (ResVal (VBool b)) = ResVal (Truth b)"
| "project_machine k t ResPanic = ResPanic"
| "project_machine k t _ = ResStuck"

definition number_result :: "num_profile \<Rightarrow> num_kind \<Rightarrow> int \<Rightarrow> num_res" where
  "number_result p k x = (if p = Checked then
     (let t = (if k = NaturalK then U128 else I128) in project_machine k t (checked_int t x))
   else if numeric_input p k x then ResVal (Number k x) else ResStuck)"

definition pair_result :: "num_profile \<Rightarrow> num_kind \<Rightarrow> int \<Rightarrow> int \<Rightarrow> num_res" where
  "pair_result p k x y = (if numeric_input p k x \<and> numeric_input p k y then ResVal (Numbers k x y)
    else if p = Checked then ResPanic else ResStuck)"

text \<open>Arithmetic on decoded structural naturals is the interface of the
  generated Peano functions. It does not make the enum implement Add.\<close>
definition binary_number :: "num_profile \<Rightarrow> num_kind \<Rightarrow> bop \<Rightarrow> int \<Rightarrow> int \<Rightarrow> num_res" where
  "binary_number p k op a b =
    (if \<not> numeric_input p k a \<or> \<not> numeric_input p k b then ResStuck
     else if p = Checked \<and> k = IntK \<and> op \<in> {OpAdd, OpSub, OpMul} then ResStuck
     else let finish = number_result p k in case op of
       OpAdd \<Rightarrow> finish (a + b)
     | OpMul \<Rightarrow> finish (a * b)
     | OpSub \<Rightarrow> finish (if k = NaturalK then max 0 (a - b) else a - b)
     | OpEq \<Rightarrow> ResVal (Truth (a = b)) | OpNe \<Rightarrow> ResVal (Truth (a \<noteq> b))
     | OpLt \<Rightarrow> ResVal (Truth (a < b)) | OpLe \<Rightarrow> ResVal (Truth (a \<le> b))
     | OpGt \<Rightarrow> ResVal (Truth (a > b)) | OpGe \<Rightarrow> ResVal (Truth (a \<ge> b))
     | OpBitAnd \<Rightarrow> if p = Wrapped \<and> k \<noteq> NaturalK then finish (a AND b) else ResStuck
     | OpBitOr \<Rightarrow> if p = Wrapped \<and> k \<noteq> NaturalK then finish (a OR b) else ResStuck
     | OpBitXor \<Rightarrow> if p = Wrapped \<and> k \<noteq> NaturalK then finish (a XOR b) else ResStuck
     | _ \<Rightarrow> ResStuck)"

datatype number_method = ToNat | ToInteger | ProjectInt | DoubleN | AbsoluteN
  | NegateN | ComplementN | LowBits | UnsignedLow | ShiftAmount | FromBits

definition unary_number :: "num_profile \<Rightarrow> num_kind \<Rightarrow> number_method \<Rightarrow> int \<Rightarrow> num_res" where
  "unary_number p k op x =
    (if p = Structural \<or> \<not> numeric_input p k x then ResStuck
     else let finish = number_result p; int_arg = (k = IntegerK);
       uint_arg = (k = NaturalK); machine = (p = Checked)
     in case op of
       ToNat \<Rightarrow> if int_arg then finish NaturalK (max x 0) else ResStuck
     | ToInteger \<Rightarrow> if uint_arg then finish IntegerK x else ResStuck
     | ProjectInt \<Rightarrow> if k = IntK then finish IntegerK x else ResStuck
     | DoubleN \<Rightarrow> if int_arg then finish IntegerK (x * 2) else ResStuck
     | AbsoluteN \<Rightarrow> if int_arg then finish IntegerK (abs x) else ResStuck
     | NegateN \<Rightarrow> if int_arg \<or> (p = Wrapped \<and> k = IntK) then finish k (- x) else ResStuck
     | ComplementN \<Rightarrow> if p = Wrapped \<and> \<not> uint_arg then finish k (NOT x) else ResStuck
     | LowBits \<Rightarrow> if machine \<and> int_arg then project_machine NaturalK U128 (ResVal (cast_int U128 x)) else ResStuck
     | UnsignedLow \<Rightarrow> if machine \<and> uint_arg then finish NaturalK x else ResStuck
     | ShiftAmount \<Rightarrow> if machine \<and> uint_arg then finish NaturalK (min x (high_int U32)) else ResStuck
     | FromBits \<Rightarrow> if machine \<and> uint_arg then finish IntegerK x else ResStuck)"

text \<open>The checked runtime special-cases zero before evaluating checked_div.
  q must fit even when a later adjustment would change the result.\<close>
definition floor_adjust :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<times> int" where
  "floor_adjust q r b =
     (if r \<noteq> 0 \<and> ((r < 0) \<noteq> (b < 0)) then (q - 1, r + b) else (q,r))"

definition checked_floor :: "int \<Rightarrow> int \<Rightarrow> num_res" where
  "checked_floor a b =
    (if \<not> bounded_int I128 a \<or> \<not> bounded_int I128 b then ResStuck
     else if b = 0 then ResVal (Numbers IntegerK 0 a)
     else let q = trunc_quot a b; r = a - q * b; z = floor_adjust q r b in
       if bounded_int I128 q then pair_result Checked IntegerK (fst z) (snd z) else ResPanic)"

definition checked_unsigned :: "int \<Rightarrow> int \<Rightarrow> num_res" where
  "checked_unsigned a b = (if bounded_int U128 a \<and> bounded_int U128 b
     then ResVal (Numbers NaturalK (a div b) (a mod b)) else ResStuck)"

definition divmod_magnitudes :: "num_profile \<Rightarrow> int \<Rightarrow> int \<Rightarrow> num_res" where
  "divmod_magnitudes p a b =
     (if p = Structural \<or> \<not> numeric_input p IntegerK a \<or> \<not> numeric_input p IntegerK b then ResStuck
      else pair_result p IntegerK (abs a div abs b) (abs a mod abs b))"

text \<open>The translation builds signed values from big-endian unsigned bytes,
  before invoking the type-specific wrapper constructor.\<close>
definition unsigned_bytes :: "int list \<Rightarrow> int" where
  "unsigned_bytes xs = foldl (\<lambda>n b. n * 256 + b) 0 xs"

definition wrapper_literal :: "num_kind \<Rightarrow> bool \<Rightarrow> int list \<Rightarrow> num_res" where
  "wrapper_literal k neg xs =
    (if list_all (\<lambda>b. 0 \<le> b \<and> b < 256) xs then
      (let m = unsigned_bytes xs; x = (if neg then -m else m)
       in number_result Wrapped k (if k = NaturalK then max 0 x else x))
     else ResStuck)"

end
