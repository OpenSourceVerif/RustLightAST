theory RL_Numbers
  imports RL_Closure
begin

unbundle bit_operations_syntax

text \<open>A BigInt is an opaque owned value. Its internal digits and allocator
  are private to num-bigint. Distinct clones have independent payloads.
  Keep the generated tuple structs visible to ordinary projections, moves,
  patterns and destruction. In particular Int contains Integer, not BigInt.\<close>

definition number_payload :: "genv \<Rightarrow> ty \<Rightarrow> int \<Rightarrow> rval option" where
  "number_payload ge t x = do {
     s \<leftarrow> wrapped_name ge t;
     case t of TyBigInt \<Rightarrow> Some (VBigInt x)
       | TyAdt (PathRef _ (Some p)) [] \<Rightarrow> do {
           a \<leftarrow> (if s = ''Int'' then do {
                 u \<leftarrow> wrapper_ty ge ''Integer'';
                 case u of TyAdt (PathRef _ (Some q)) [] \<Rightarrow> Some (VCtor q (last q) [VBigInt x])
                     | _ \<Rightarrow> None }
               else Some (VBigInt (if s = ''Nat'' then max 0 x else x)));
           Some (VCtor p (last p) [a]) }
       | _ \<Rightarrow> None }"

definition number_value :: "genv \<Rightarrow> ty \<Rightarrow> rval \<Rightarrow> int option" where
  "number_value ge t v = do {
      z \<leftarrow> (case v of VBigInt a \<Rightarrow> Some a | VCtor _ _ [VBigInt a] \<Rightarrow> Some a
           | VCtor _ _ [VCtor _ _ [VBigInt a]] \<Rightarrow> Some a | _ \<Rightarrow> None);
      if number_payload ge t z = Some v then Some z else None }"

definition number_result :: "genv \<Rightarrow> ty \<Rightarrow> int \<Rightarrow> eval_res" where
  "number_result ge t z = (case number_payload ge t z of None \<Rightarrow> ResStuck | Some v \<Rightarrow> ResVal v)"

definition number_binop :: "genv \<Rightarrow> bop \<Rightarrow> ty \<Rightarrow> int \<Rightarrow> int \<Rightarrow> eval_res" where
  "number_binop ge op t a b = (let out = number_result ge t in
      case op of OpAdd \<Rightarrow> out (a+b) | OpSub \<Rightarrow> out (a-b) | OpMul \<Rightarrow> out (a*b)
       | OpBitAnd \<Rightarrow> out (a AND b) | OpBitOr \<Rightarrow> out (a OR b) | OpBitXor \<Rightarrow> out (a XOR b)
       | OpDiv \<Rightarrow> if b = 0 then ResPanic else out (trunc_quot a b)
       | OpRem \<Rightarrow> if b = 0 then ResPanic else out (a - trunc_quot a b * b)
       | OpShl \<Rightarrow> if b < 0 then ResStuck else out (push_bit (nat b) a)
       | _ \<Rightarrow> if comparison op then int_binop op I128 a I128 b else ResStuck)"

definition number_arg :: "genv \<Rightarrow> ty \<Rightarrow> rval \<Rightarrow> int action" where
  "number_arg ge t v = (if t = TyRef None Shared TyBigInt then
       (case v of VRef Shared p \<Rightarrow> do { x \<leftarrow> read_place p; require_v (number_value ge TyBigInt x) }
        | _ \<Rightarrow> emit ResStuck)
     else if t = TyInt Usize then
       (case v of VInt Usize x \<Rightarrow> pure_v x | _ \<Rightarrow> emit ResStuck)
     else require_v (number_value ge t v))"

definition number_operator :: "genv \<Rightarrow> (expr \<Rightarrow> rval action) \<Rightarrow> (expr \<Rightarrow> rval action) \<Rightarrow>
    expr \<Rightarrow> ty \<Rightarrow> rval action" where
  "number_operator ge sub ref e t = (case e of Expr node ann \<Rightarrow>
    if ann \<noteq> Some t then emit ResStuck else case node of
      ELit (LInt z None) \<Rightarrow> (if t = TyBigInt \<or> z = 0 then emit (number_result ge t z) else emit ResStuck)
    | EBinOp op l r \<Rightarrow> do {
        a \<leftarrow> require_v (typeof_expr l); b \<leftarrow> require_v (typeof_expr r);
        if wrapped_binary ge op a b \<noteq> Some t then emit ResStuck else do {
          v \<leftarrow> (if comparison op then ref l else sub l); x \<leftarrow> number_arg ge a v;
          w \<leftarrow> (if comparison op then ref r else sub r); y \<leftarrow> number_arg ge b w;
          emit (number_binop ge op t x y) } }
    | EUnOp op u \<Rightarrow> (if \<not> wrapped_unary ge op t then emit ResStuck else do {
        v \<leftarrow> sub u; x \<leftarrow> number_arg ge t v;
        emit (number_result ge t (if op = OpNeg then -x else NOT x)) })
    | _ \<Rightarrow> emit ResStuck)"

definition number_method :: "genv \<Rightarrow> sym_id \<Rightarrow> ty \<Rightarrow> rval \<Rightarrow> eval_res" where
  "number_method ge n t v = (case v of VBigInt x \<Rightarrow>
     (if name_text (symbols ge) n = ''abs'' \<and> t = TyBigInt then ResVal (VBigInt (abs x))
      else if name_text (symbols ge) n = ''from_bigint'' \<and> t \<noteq> TyBigInt
           then number_result ge t x else ResStuck)
    | _ \<Rightarrow> ResStuck)"

end
