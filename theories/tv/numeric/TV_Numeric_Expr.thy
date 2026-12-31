theory TV_Numeric_Expr
  imports TV_Numeric_Props
begin

section \<open>Numeric observations of expression bodies\<close>

text \<open>This partial observer works on parsed expression bodies under explicit
  contracts for the selected profile. Its inputs require a well-typed
  monomorphic program and the canonical library bindings. Rust name spelling
  is not a proof of those contracts. The observer does not check linear
  use, infer types, elaborate imports or prove that a crate satisfies them.
  Unsupported constructs give ResStuck. Only the selected branch is run.\<close>

type_synonym num_env = "(sym_id \<times> (bool \<times> int)) list"

definition is_nat_form :: "num_profile \<Rightarrow> symtab \<Rightarrow> ty \<Rightarrow> bool" where
  "is_nat_form p tab t = (case t of
     TyInt U128 \<Rightarrow> p = Checked
   | TyAdt path [] \<Rightarrow> p = Wrapped \<and> map (name_text tab) (written_path path) =
        [''crate'', ''Rust_Source_BigInt'', ''Nat'']
   | _ \<Rightarrow> False)"

fun bind_number :: "num_profile \<Rightarrow> symtab \<Rightarrow> pat \<times> ty \<Rightarrow> int \<Rightarrow> (sym_id \<times> (bool \<times> int)) option" where
  "bind_number p tab (pat,t) x =
    (let valid = (case t of TyRef _ Shared u \<Rightarrow> is_nat_form p tab u | _ \<Rightarrow> is_nat_form p tab t);
         by_ref = (case t of TyRef _ Shared _ \<Rightarrow> True | _ \<Rightarrow> False)
     in if valid \<and> numeric_input p NaturalK x then
       (case pat of PRawIdent n \<Rightarrow> Some (n,by_ref,x) | PVar Shared (Raw n) \<Rightarrow> Some (n,by_ref,x)
        | _ \<Rightarrow> None) else None)"

definition read_numeric :: "num_env \<Rightarrow> sym_id \<Rightarrow> bool \<Rightarrow> num_res" where
  "read_numeric env i b = (case map_of env i of
     Some (r,x) \<Rightarrow> if r = b then ResVal (Number NaturalK x) else ResStuck
   | _ \<Rightarrow> ResStuck)"

fun numeric_bind :: "num_res \<Rightarrow> (num_out \<Rightarrow> num_res) \<Rightarrow> num_res" where
  "numeric_bind (ResVal v) f = f v"
| "numeric_bind ResPanic f = ResPanic"
| "numeric_bind ResTimeout f = ResTimeout"
| "numeric_bind _ f = ResStuck"

definition numeric_pair :: "num_profile \<Rightarrow> bop \<Rightarrow> num_res \<Rightarrow> (unit \<Rightarrow> num_res) \<Rightarrow> num_res" where
  "numeric_pair p op l r = numeric_bind l (\<lambda>v. case v of
      Number NaturalK a \<Rightarrow> numeric_bind (r ()) (\<lambda>w. case w of
         Number NaturalK b \<Rightarrow> binary_number p NaturalK op a b | _ \<Rightarrow> ResStuck)
    | _ \<Rightarrow> ResStuck)"

definition numeric_branch :: "num_res \<Rightarrow> (unit \<Rightarrow> num_res) \<Rightarrow> (unit \<Rightarrow> num_res) \<Rightarrow> num_res" where
  "numeric_branch c yes no = numeric_bind c (\<lambda>v. case v of Truth b \<Rightarrow>
     (if b then yes () else no ()) | _ \<Rightarrow> ResStuck)"

definition checked_call :: "symtab \<Rightarrow> expr \<Rightarrow> bool \<Rightarrow> (expr \<Rightarrow> num_res) \<Rightarrow> num_res" where
  "checked_call tab e unwrap visit = (case e of
     Expr (ECall (Expr (EPath path []) _) [] [l,r]) _ \<Rightarrow>
        (let ns = map (name_text tab) (written_path path);
             invoke = (\<lambda>op. numeric_pair Checked op (visit l) (\<lambda>_. visit r))
         in if unwrap \<and> ns = [''u128'',''checked_add''] then invoke OpAdd
          else if unwrap \<and> ns = [''u128'',''checked_mul''] then invoke OpMul
          else if \<not> unwrap \<and> ns = [''u128'',''saturating_sub''] then invoke OpSub
          else ResStuck)
    | _ \<Rightarrow> ResStuck)"

type_synonym num_call = "path_id \<Rightarrow> int list \<Rightarrow> num_res"

fun literal_octet :: "expr \<Rightarrow> int option" where
  "literal_octet (Expr (ELit (LInt x tag)) _) =
     (if (tag = None \<or> tag = Some U8) \<and> 0 \<le> x \<and> x < 256 then Some x else None)"
| "literal_octet _ = None"

definition bigint_call :: "symtab \<Rightarrow> path_id \<Rightarrow> expr list \<Rightarrow> (expr \<Rightarrow> num_res) \<Rightarrow> num_res option" where
  "bigint_call tab path args visit =
     (let ns = map (name_text tab) path in
      if ns = [''crate'',''Rust_Source_BigInt'',''nat_of_integer''] then
         Some (case args of [a] \<Rightarrow> numeric_bind (visit a) (\<lambda>v. case v of
             Number IntegerK x \<Rightarrow> unary_number Wrapped IntegerK ToNat x | _ \<Rightarrow> ResStuck)
               | _ \<Rightarrow> ResStuck)
      else if ns = [''crate'',''Rust_Source_BigInt'',''Integer'',''from_bigint''] then
         Some (case args of [Expr (ECall (Expr (EPath f []) _) []
           [Expr (EPath sign []) _, Expr (EBorrow Shared (Expr (EArray bs) _)) _]) _] \<Rightarrow>
             (let sg = map (name_text tab) (written_path sign)
              in if map (name_text tab) (written_path f) =
                    [''num_bigint'',''BigInt'',''from_bytes_be''] \<and>
                    sg \<in> {[''num_bigint'',''Sign'',''Plus''],[''num_bigint'',''Sign'',''Minus'']}
                 then (case ty_map_options literal_octet bs of
                   Some xs \<Rightarrow> wrapper_literal IntegerK (last sg = ''Minus'') xs
                 | None \<Rightarrow> ResStuck)
                 else ResStuck)
          | _ \<Rightarrow> ResStuck)
      else None)"

fun number_actuals :: "(expr \<Rightarrow> num_res) \<Rightarrow> expr list \<Rightarrow> (int list \<Rightarrow> num_res) \<Rightarrow> num_res" where
  "number_actuals visit [] cont = cont []"
| "number_actuals visit (x#xs) cont = numeric_bind (visit x) (\<lambda>v. case v of
    Number NaturalK n \<Rightarrow> number_actuals visit xs (\<lambda>ns. cont (n#ns)) | _ \<Rightarrow> ResStuck)"

definition number_invoke :: "num_profile \<Rightarrow> symtab \<Rightarrow> num_env \<Rightarrow> num_call \<Rightarrow>
    expr \<Rightarrow> (expr \<Rightarrow> num_res) \<Rightarrow> num_res" where
  "number_invoke p tab env call e visit = (case e of Expr (ECall f [] args) _ \<Rightarrow>
      (case written_callee f of Some (path,[]) \<Rightarrow>
        (if path = [] \<or> (length path = 1 \<and> map_of env (hd path) \<noteq> None) then ResStuck
         else if p = Checked \<and> map (name_text tab) path = [''u128'',''saturating_sub'']
           then checked_call tab e False visit
         else case (if p = Wrapped then bigint_call tab path args visit else None) of
            Some r \<Rightarrow> r | None \<Rightarrow> number_actuals visit args (call path))
       | _ \<Rightarrow> ResStuck)
    | _ \<Rightarrow> ResStuck)"


fun numeric_expr :: "nat \<Rightarrow> num_profile \<Rightarrow> symtab \<Rightarrow> num_env \<Rightarrow> num_call \<Rightarrow> expr \<Rightarrow> num_res" where
  "numeric_expr fuel p tab env call e = (case fuel of 0 \<Rightarrow> ResTimeout | Suc k \<Rightarrow>
    (let visit = numeric_expr k p tab env call in case e of Expr node _ \<Rightarrow> (case node of
      EVar (Raw n) \<Rightarrow> read_numeric env n False
    | EUnOp OpDeref (Expr (EVar (Raw n)) _) \<Rightarrow> read_numeric env n True
    | EUnOp OpNot a \<Rightarrow> numeric_branch (visit a) (\<lambda>_. ResVal (Truth False)) (\<lambda>_. ResVal (Truth True))
    | ELit (LInt x (Some U128)) \<Rightarrow> if p = Checked \<and> bounded_int U128 x
        then ResVal (Number NaturalK x) else ResStuck
    | EMethod a n [] [] None \<Rightarrow>
         if name_text tab n = ''clone'' then visit a
         else if p = Checked \<and> name_text tab n = ''unwrap'' then checked_call tab a True visit
         else ResStuck
    | ECall _ _ _ \<Rightarrow> number_invoke p tab env call e visit
    | EPath path [] \<Rightarrow> if p = Wrapped \<and> map (name_text tab) (written_path path) =
          [''crate'',''Rust_Source_BigInt'',''Nat'',''ZERO''] then ResVal (Number NaturalK 0) else ResStuck
    | EBinOp OpAnd l r \<Rightarrow> numeric_branch (visit l)
        (\<lambda>_. numeric_branch (visit r) (\<lambda>_. ResVal (Truth True)) (\<lambda>_. ResVal (Truth False)))
        (\<lambda>_. ResVal (Truth False))
    | EBinOp OpOr l r \<Rightarrow> numeric_branch (visit l) (\<lambda>_. ResVal (Truth True))
        (\<lambda>_. numeric_branch (visit r) (\<lambda>_. ResVal (Truth True)) (\<lambda>_. ResVal (Truth False)))
    | EBinOp op l r \<Rightarrow> if op \<in> {OpEq,OpNe,OpLt,OpLe,OpGt,OpGe} \<or>
                         (p = Wrapped \<and> op \<in> {OpAdd,OpSub,OpMul})
        then numeric_pair p op (visit l) (\<lambda>_. visit r) else ResStuck
    | EBlock (Body [] (Some a)) \<Rightarrow> visit a
    | EIf c (Body [] (Some a)) (Some b) \<Rightarrow> numeric_branch (visit c) (\<lambda>_. visit a) (\<lambda>_. visit b)
    | _ \<Rightarrow> ResStuck)))"

definition observe_numeric_fn :: "nat \<Rightarrow> num_profile \<Rightarrow> symtab \<Rightarrow> num_call \<Rightarrow> fn_decl \<Rightarrow> int list \<Rightarrow> num_res" where
  "observe_numeric_fn k p tab call f xs = (case f of
    FnDecl [] Pub (FnSig _ [] args (Some ret) []) (Body [] (Some e)) \<Rightarrow>
     (if p = Structural \<or> length args \<noteq> length xs then ResStuck else
       (case ty_map_options (\<lambda>(a,x). bind_number p tab a x) (zip args xs) of
         None \<Rightarrow> ResStuck
       | Some env \<Rightarrow> if \<not> distinct (map fst env) then ResStuck else
          numeric_bind (numeric_expr k p tab env call e) (\<lambda>v. case v of
             Number NaturalK n \<Rightarrow> if is_nat_form p tab ret \<and> numeric_input p NaturalK n
               then ResVal v else ResStuck
           | Truth b \<Rightarrow> if ret = TyBool then ResVal v else ResStuck
           | _ \<Rightarrow> ResStuck)))
   | _ \<Rightarrow> ResStuck)"

text \<open>Each recursive call looks up the callee in the lexical module of
  its caller. The bound on recursive calls is independent of expression
  depth. Exhaustion of either bound remains observable.\<close>
fun run_numeric :: "nat \<Rightarrow> nat \<Rightarrow> genv \<Rightarrow> num_profile \<Rightarrow> path_id \<Rightarrow> int list \<Rightarrow> num_res" where
  "run_numeric depth k ge p path xs = (case depth of 0 \<Rightarrow> ResTimeout | Suc d \<Rightarrow>
    (case function_context ge path of None \<Rightarrow> ResStuck
    | Some (_,m,f) \<Rightarrow>
       (let call = (\<lambda>q args. case lookup_path ge (fn_table ge) m q of
           Some r \<Rightarrow> run_numeric d k ge p r args | None \<Rightarrow> ResStuck)
        in if external_crate_is_visible ge m (if p = Checked then ''u128'' else ''num_bigint'')
           then observe_numeric_fn k p (symbols ge) call f xs else ResStuck)))"

lemma numeric_deadline:
  "run_numeric 0 k ge p path args = ResTimeout"
  "numeric_expr 0 p tab env call e = ResTimeout"
  by simp_all

lemma numeric_actuals_abort:
  "visit e = ResPanic \<Longrightarrow> number_actuals visit (e#tail) cont = ResPanic"
  "visit e = ResTimeout \<Longrightarrow> number_actuals visit (e#tail) cont = ResTimeout"
  by simp_all


lemma numeric_short_circuit:
  "numeric_branch (ResVal (Truth True)) yes no = yes ()"
  "numeric_branch (ResVal (Truth False)) yes no = no ()"
  "numeric_branch ResPanic yes no = ResPanic"
  "numeric_pair p op ResPanic r = ResPanic"
  "numeric_pair p op ResTimeout r = ResTimeout"
  by (simp_all add: numeric_branch_def numeric_pair_def)

lemma observe_no_bad_arity:
  assumes "length args \<noteq> length xs"
  shows "observe_numeric_fn k p tab call (FnDecl [] Pub (FnSig n [] args (Some t) [])
    (Body [] (Some e))) xs = ResStuck"
  using assms by (simp add: observe_numeric_fn_def)

end
