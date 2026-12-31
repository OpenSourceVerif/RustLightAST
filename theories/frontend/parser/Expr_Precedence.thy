theory Expr_Precedence
  imports Parse_Types
begin

fun write_operator :: "bop \<Rightarrow> string \<times> nat" where
  "write_operator OpOr = (''||'', 2)"
| "write_operator OpAnd = (''&&'', 3)"
| "write_operator OpEq = (''=='', 4)"
| "write_operator OpNe = (''!='', 4)"
| "write_operator OpLt = (''<'', 4)"
| "write_operator OpLe = (''<='', 4)"
| "write_operator OpGt = (''>'', 4)"
| "write_operator OpGe = (''>='', 4)"
| "write_operator OpBitOr = (''|'', 5)"
| "write_operator OpBitXor = (''^'', 6)"
| "write_operator OpBitAnd = (''&'', 7)"
| "write_operator OpShl = (''<<'', 8)"
| "write_operator OpShr = (''>>'', 8)"
| "write_operator OpAdd = (''+'', 9)"
| "write_operator OpSub = (''-'', 9)"
| "write_operator OpMul = (''*'', 10)"
| "write_operator OpDiv = (''/'', 10)"
| "write_operator OpRem = (''%'', 10)"

definition operators :: "(string \<times> (bop \<times> nat)) list" where
  "operators = map (\<lambda>b. let (s,p) = write_operator b in (s,(b,p)))
    [OpOr, OpAnd, OpEq, OpNe, OpLt, OpLe, OpGt, OpGe, OpBitOr, OpBitXor, OpBitAnd, OpShl, OpShr, OpAdd, OpSub, OpMul, OpDiv, OpRem]"

lemmas operators_code [code] = operators_def[simplified list.map write_operator.simps case_prod_conv Let_def]

definition read_operator :: "string \<Rightarrow> (bop \<times> nat) option" where
  "read_operator s = map_of operators s"

lemma read_write_operator:
  "read_operator (fst (write_operator b)) = Some (b, snd (write_operator b))"
  by (cases b; simp add: read_operator_def operators_code)

fun block_expression :: "expr \<Rightarrow> bool" where
  "block_expression (Expr k _) = (case k of EBlock _ \<Rightarrow> True | EIf _ _ _ \<Rightarrow> True
     | EIfLet _ _ _ _ \<Rightarrow> True | EIfLetChain _ _ _ \<Rightarrow> True | EMatch _ _ \<Rightarrow> True
     | ELoop _ \<Rightarrow> True | EWhile _ _ \<Rightarrow> True | _ \<Rightarrow> False)"

definition cast_precedence :: nat where "cast_precedence = 11"
definition unary_precedence :: nat where "unary_precedence = 12"
definition postfix_precedence :: nat where "postfix_precedence = 13"

end
