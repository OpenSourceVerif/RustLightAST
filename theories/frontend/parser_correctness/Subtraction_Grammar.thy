theory Subtraction_Grammar
  imports RustLight_Syntax.Lexer
begin

text \<open>The operands 0 and 1 can occur at any depth. Each binary operation
  has its own parentheses. A question mark occupies an invalid operand slot,
  so the input domain also contains ill-formed bodies.\<close>

datatype fragment = ZeroDigit | OneDigit | BadOperand | Difference fragment fragment

fun operand_token :: "fragment \<Rightarrow> lexeme" where
  "operand_token ZeroDigit = Atom LiteralTok ''0''"
| "operand_token OneDigit = Atom LiteralTok ''1''"
| "operand_token BadOperand = Atom PunctTok ''?''"
| "operand_token (Difference a b) =
     Group Round [operand_token a, Atom PunctTok ''-'', operand_token b]"

abbreviation digit_expr where
  "digit_expr n \<equiv> Expr (ELit (LInt n None)) None"
abbreviation sub_expr where
  "sub_expr a b \<equiv> Expr (EBinOp OpSub a b) None"

inductive derives :: "lexeme \<Rightarrow> expr \<Rightarrow> bool" where
  zero: "derives (Atom LiteralTok ''0'') (digit_expr 0)"
| one: "derives (Atom LiteralTok ''1'') (digit_expr 1)"
| minus: "derives l a \<Longrightarrow> derives r b \<Longrightarrow>
    derives (Group Round [l, Atom PunctTok ''-'', r]) (sub_expr a b)"

definition function_tokens :: "fragment \<Rightarrow> lexeme list" where
  "function_tokens q = [Atom NameTok ''fn'', Atom NameTok ''f'', Group Round [],
                          Group Curly [operand_token q]]"

definition function_module :: "sym_id \<Rightarrow> expr \<Rightarrow> module" where
  "function_module n e = Module [] [IFn (FnDecl [] Priv (FnSig n [] [] None [])
                             (Body [] (Some e)))]"

end
