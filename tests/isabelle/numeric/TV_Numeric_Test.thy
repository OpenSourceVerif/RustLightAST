theory TV_Numeric_Test
  imports "RustLight_TV_Numeric.TV_Numeric_Expr"
begin

lemma boundary_tests:
  "binary_number Checked NaturalK OpAdd (high_int U128) 1 = ResPanic"
  "binary_number Checked NaturalK OpSub 1 7 = ResVal (Number NaturalK 0)"
  "binary_number Checked IntegerK OpSub (low_int I128) 1 = ResPanic"
  "checked_floor (low_int I128) (-1) = ResPanic"
  "checked_floor (-7) 3 = ResVal (Numbers IntegerK (-3) 2)"
  "checked_floor 7 (-3) = ResVal (Numbers IntegerK (-3) (-2))"
  "checked_floor 1 (low_int I128) = ResVal (Numbers IntegerK (-1) (low_int I128 + 1))"
  "checked_floor (low_int I128) 0 = ResVal (Numbers IntegerK 0 (low_int I128))"
  "checked_unsigned 17 0 = ResVal (Numbers NaturalK 0 17)"
  "divmod_magnitudes Checked (low_int I128) 0 = ResPanic"
  "divmod_magnitudes Checked (low_int I128) 2 = ResVal (Numbers IntegerK (2^126) 0)"
  "unary_number Checked IntegerK AbsoluteN (low_int I128) = ResPanic"
  "unary_number Checked NaturalK ToInteger (2^127) = ResPanic"
  "unary_number Checked IntegerK LowBits (-1) = ResVal (Number NaturalK (high_int U128))"
  "unary_number Checked NaturalK ShiftAmount (2^127) = ResVal (Number NaturalK (high_int U32))"
  "unary_number Checked IntegerK ToNat (-1) = ResVal (Number NaturalK 0)"
  "binary_number Wrapped NaturalK OpMul (2^160) (2^130) = ResVal (Number NaturalK (2^290))"
  "divmod_magnitudes Wrapped (-11) 0 = ResVal (Numbers IntegerK 0 11)"
  "wrapper_literal NaturalK True [1,0] = ResVal (Number NaturalK 0)"
  "wrapper_literal IntegerK True [1,0] = ResVal (Number IntegerK (-256))"
  by eval+

text \<open>Invalid inputs, invalid bytes and absent operations do not run.\<close>
lemma invalid_tests:
  "binary_number Wrapped NaturalK OpAdd (-1) 2 = ResStuck"
  "binary_number Checked NaturalK OpAdd (2^160) 0 = ResStuck"
  "binary_number Checked IntegerK OpAdd (2^130) 0 = ResStuck"
  "binary_number Structural IntegerK OpAdd 0 0 = ResStuck"
  "binary_number Wrapped NaturalK OpDiv 2 0 = ResStuck"
  "wrapper_literal IntegerK False [256] = ResStuck"
  "wrapper_literal IntegerK False [-1] = ResStuck"
  "binary_number Checked IntK OpAdd 0 1 = ResStuck"
  "binary_number Checked IntK OpSub 7 1 = ResStuck"
  "binary_number Checked IntK OpMul 7 1 = ResStuck"
  "numeric_expr 4 Checked initial_symtab [] (\<lambda>_. \<lambda>_. ResStuck)
     (Expr (EBinOp OpAdd (Expr (ELit (LInt 1 (Some U128))) None)
                         (Expr (ELit (LInt 2 (Some U128))) None)) None) = ResStuck"
  "numeric_expr 0 Wrapped initial_symtab [] (\<lambda>_. \<lambda>_. ResStuck)
     (Expr (ELit (LInt 0 None)) None) = ResTimeout"
  by eval+

end
