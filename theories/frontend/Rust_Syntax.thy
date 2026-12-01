theory Rust_Syntax
  imports Parse_Types
begin

definition operators :: "(string \<times> (bop \<times> nat)) list" where
  "operators =
    [(''||'', (OpOr, 2)), (''&&'', (OpAnd, 3)),
     (''=='', (OpEq, 4)), (''!='', (OpNe, 4)), (''<'', (OpLt, 4)),
     (''<='', (OpLe, 4)), (''>'', (OpGt, 4)), (''>='', (OpGe, 4)),
     (''|'', (OpBitOr, 5)), (''^'', (OpBitXor, 6)), (''&'', (OpBitAnd, 7)),
     (''<<'', (OpShl, 8)), (''>>'', (OpShr, 8)),
     (''+'', (OpAdd, 9)), (''-'', (OpSub, 9)), (''*'', (OpMul, 10)),
     (''/'', (OpDiv, 10)), (''%'', (OpRem, 10))]"

definition read_operator :: "string \<Rightarrow> (bop \<times> nat) option" where
  "read_operator s = map_of operators s"

definition write_operator :: "bop \<Rightarrow> string \<times> nat" where
  "write_operator op = (case find (\<lambda>(s, (b,p)). b = op) operators of
    Some (s, (_,p)) \<Rightarrow> (s,p) | None \<Rightarrow> ([], 0))"

fun block_expression :: "expr \<Rightarrow> bool" where
  "block_expression (Expr k _) = (case k of EBlock _ \<Rightarrow> True | EIf _ _ _ \<Rightarrow> True
     | EMatch _ _ \<Rightarrow> True | ELoop _ \<Rightarrow> True | _ \<Rightarrow> False)"

definition cast_precedence :: nat where "cast_precedence = 11"
definition unary_precedence :: nat where "unary_precedence = 12"
definition postfix_precedence :: nat where "postfix_precedence = 13"

end
