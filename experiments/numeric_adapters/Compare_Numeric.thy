theory Compare_Numeric
  imports RustLight_TV_Numeric.TV_Numeric_Test "RustLight_Semantics.RL_Diff_Export"
begin

text \<open>Differential observations only. The four composites exercise actual
  generated functions in addition to the calls into the two runtime libraries.\<close>

definition test_call where
  "test_call p label x y z bytes =
   (if label = ''count'' then number_result p NaturalK x
    else if label = ''branch'' then binary_number p NaturalK OpAdd (if x < y then x else y) z
    else if label = ''delta'' then (if x < y then binary_number p NaturalK OpSub y x
                                     else binary_number p NaturalK OpSub x y)
    else if label = ''less'' then binary_number p NaturalK OpLt x y
    else if label = ''mag'' then divmod_magnitudes p x y
    else if label = ''floor'' then checked_floor x y
    else if label = ''unsigned'' then checked_unsigned x y
    else if label = ''lit'' then wrapper_literal IntegerK (x < 0) bytes
    else if label = ''litnat'' then wrapper_literal NaturalK (x < 0) bytes
    else if label = ''add'' then binary_number p IntegerK OpAdd x y
    else if label = ''sub'' then binary_number p IntegerK OpSub x y
    else if label = ''mul'' then binary_number p IntegerK OpMul x y
    else if label = ''and'' then binary_number p IntegerK OpBitAnd x y
    else if label = ''or'' then binary_number p IntegerK OpBitOr x y
    else if label = ''xor'' then binary_number p IntegerK OpBitXor x y
    else if label = ''intadd'' then binary_number p IntK OpAdd x y
    else if label = ''intsub'' then binary_number p IntK OpSub x y
    else if label = ''intmul'' then binary_number p IntK OpMul x y
    else if label = ''intand'' then binary_number p IntK OpBitAnd x y
    else if label = ''intor'' then binary_number p IntK OpBitOr x y
    else if label = ''intxor'' then binary_number p IntK OpBitXor x y
    else if label = ''nadd'' then binary_number p NaturalK OpAdd x y
    else if label = ''nsub'' then binary_number p NaturalK OpSub x y
    else if label = ''nmul'' then binary_number p NaturalK OpMul x y
    else if label = ''neg'' then unary_number p IntegerK NegateN x
    else if label = ''intneg'' then unary_number p IntK NegateN x
    else if label = ''not'' then unary_number p IntegerK ComplementN x
    else if label = ''intnot'' then unary_number p IntK ComplementN x
    else if label = ''nat'' then unary_number p IntegerK ToNat x
    else if label = ''signed'' then unary_number p NaturalK ToInteger x
    else if label = ''proj'' then unary_number p IntK ProjectInt x
    else if label = ''low'' then unary_number p IntegerK LowBits x
    else if label = ''ulow'' then unary_number p NaturalK UnsignedLow x
    else if label = ''bits'' then unary_number p NaturalK FromBits x
    else if label = ''amount'' then unary_number p NaturalK ShiftAmount x
    else if label = ''abs'' then unary_number p IntegerK AbsoluteN x
    else if label = ''double'' then unary_number p IntegerK DoubleN x
    else ResStuck)"

definition sample :: "integer \<Rightarrow> String.literal \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow>
    integer list \<Rightarrow> integer \<times> integer \<times> integer" where
  "sample profile label a b c bytes = (let
     p = (if profile = 0 then Structural else if profile = 1 then Wrapped else Checked);
     r = test_call p (String.explode label) (int_of_integer a) (int_of_integer b)
        (int_of_integer c) (map int_of_integer bytes)
    in case r of
        ResVal (Number k x) \<Rightarrow> (1,integer_of_int x,0)
      | ResVal (Numbers k q s) \<Rightarrow> (2,integer_of_int q,integer_of_int s)
      | ResVal (Truth v) \<Rightarrow> (3,if v then 1 else 0,0)
      | ResPanic \<Rightarrow> (0,0,0)
      | _ \<Rightarrow> (4,0,0))"

ML \<open>
local
  val run = @{code sample}
  fun bytes i = if i < 256 then [i] else bytes (i div 256) @ [i mod 256]
  fun profile "peano" = 0 | profile "bigint" = 1 | profile "u128" = 2
    | profile p = error ("Unknown adapter " ^ p)
  fun decimal x = if x < 0 then "-" ^ Int.toString (~x) else Int.toString x
  fun label (1,(x,_)) = "value " ^ decimal x
    | label (2,(x,y)) = "pair " ^ decimal x ^ " " ^ decimal y
    | label (3,(x,_)) = "bool " ^ decimal x
    | label (0,_) = "panic"
    | label _ = error "Unsupported call"
  fun decode s = let val i = if String.isPrefix "-" s then ~(the (Int.fromString (String.extract (s,1,NONE)))) else the (Int.fromString s)
    in if decimal i = s then i else error ("Bad number " ^ s) end
  fun row line = case space_explode "\t" line of
    [key,p,name,a,b,c] =>
      let val x = decode a
          val bs = if String.isPrefix "lit" name then bytes (abs x) else []
      in key ^ "\t" ^ label (run (profile p) name x (decode b) (decode c) bs) ^ "\n" end
    | _ => error "Invalid input"
in
  val results = map row (File.read_lines (Path.explode (getenv "NUMERIC_GRID")))
  val _ = File.write_list (Path.explode (getenv "NUMERIC_OUT")) results
  val _ = writeln ("Compared grid size " ^ decimal (length results))
end
\<close>
end
