theory RL_Check_Instance
  imports RL_Instances
begin

section \<open>Checking one instantiation without filtering the crate\<close>

fun callable_ty :: "ty \<Rightarrow> (ty list \<times> ty) option" where
  "callable_ty (TyDynFn ts t) = Some (ts,t)"
| "callable_ty (TyRef _ _ t) = callable_ty t"
| "callable_ty (TyRc t) = callable_ty t"
| "callable_ty (TyBox t) = callable_ty t"
| "callable_ty _ = None"

fun index_ty :: "ty \<Rightarrow> ty option" where
  "index_ty (TyArray t _) = Some t" | "index_ty (TySlice t) = Some t"
| "index_ty (TyRef _ _ t) = index_ty t" | "index_ty (TyBox t) = index_ty t"
| "index_ty (TyRc t) = index_ty t" | "index_ty _ = None"

definition ctor_i :: "genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> (fields \<times> ty list \<times> ty \<times> ty list) infer" where
  "ctor_i ge p ts = do {
     (owner,fs) \<leftarrow> lift_i (map_of (ctor_table ge) p);
     item \<leftarrow> lift_i (map_of (adt_table ge) owner);
     env \<leftarrow> instantiate_i (adt_formals item) ts;
     let us = map snd env;
     (_,args,t) \<leftarrow> lift_i (applied_ctor ge p us);
     pure_i (fs,args,t,us) }"

definition path_i :: "genv \<Rightarrow> path_ref \<Rightarrow> ty list \<Rightarrow> ty option \<Rightarrow> expr infer" where
  "path_i ge path ts want = do {
     p \<leftarrow> lift_i (resolved_path path);
     let finish = (\<lambda>us. annotate_i want (EPath path us));
     case function_context ge p of
       Some (scope,m,FnDecl _ _ (FnSig n gs args ret ws) _) \<Rightarrow> do {
         theta \<leftarrow> instantiate_i gs ts;
         t \<leftarrow> lift_i (signature_at scope m theta (inherent_self scope p) (FnSig n gs args ret ws));
         finish (map snd theta) t }
     | None \<Rightarrow> (case map_of (const_table ge) p of
          Some (t,_) \<Rightarrow> do { guard_i (ts = []); u \<leftarrow> lift_i (type_at ge (butlast p) [] None t); finish [] u }
        | None \<Rightarrow> do {
          (fs,args,t,us) \<leftarrow> ctor_i ge p ts;
          case fs of FUnit \<Rightarrow> finish us t | FTuple _ \<Rightarrow> finish us (TyDynFn args t)
            | _ \<Rightarrow> lift_i None }) }"

definition closure_i ::
  "inference \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> (ty \<Rightarrow> ty option) \<Rightarrow> bool \<Rightarrow>
    (pat \<times> ty option) list \<Rightarrow> ty option \<Rightarrow> expr \<Rightarrow> ty option \<Rightarrow> expr infer" where
  "closure_i prev ge m env norm mv args rt e want = do {
     let arg_ty = (\<lambda>ann. case ann of None \<Rightarrow> fresh_ivar IKGeneral | Some t \<Rightarrow> lift_i (norm t));
     ts \<leftarrow> list_i (arg_ty \<circ> snd) args; result \<leftarrow> arg_ty rt;
     let t = TyDynFn ts result;
     expect_ty t want;
     bindings \<leftarrow> list_i (\<lambda>(p,u). infer_pattern ge p u) (zip (map fst args) ts);
     x \<leftarrow> infer_node_at prev ge m (concat bindings @ env) result e (Some result);
     pure_i (Expr (EClosure mv (zip (map fst args) (map Some ts)) (Some result) x) (Some t)) }"

fun direct_break :: "blk \<Rightarrow> bool" where
  "direct_break (Body ss tail) = (SBreak \<in> set ss)"

fun has_exit :: "expr \<Rightarrow> bool list \<Rightarrow> bool" where
  "has_exit (Expr node _) children = (let nested = list_ex id children in case node of
      ELoop _ \<Rightarrow> False | EWhile _ _ \<Rightarrow> False | EClosure _ _ _ _ \<Rightarrow> False
    | EBlock b \<Rightarrow> direct_break b \<or> nested
    | EIf _ b _ \<Rightarrow> direct_break b \<or> nested
    | EIfLet _ _ b _ \<Rightarrow> direct_break b \<or> nested
    | EIfLetChain _ b _ \<Rightarrow> direct_break b \<or> nested
    | _ \<Rightarrow> nested)"

fun infer_conditions :: "inference \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> ty \<Rightarrow>
   (pat option \<times> expr) list \<Rightarrow> ((pat option \<times> expr) list \<times> local_types) infer" where
  "infer_conditions prev ge m env ret [] = pure_i ([],env)"
| "infer_conditions prev ge m env ret ((p,e)#cs) = do {
     x \<leftarrow> infer_node_at prev ge m env ret e (if p = None then Some TyBool else None);
     t \<leftarrow> lift_i (typeof_expr x);
     bs \<leftarrow> (case p of None \<Rightarrow> pure_i [] | Some q \<Rightarrow> infer_pattern ge q t);
     (ys,env') \<leftarrow> infer_conditions prev ge m (bs @ env) ret cs;
     pure_i ((p,x)#ys,env') }"

text \<open>As in Rust, a known reference parameter reborrows an
  exclusive reference. A by-value parameter with an unconstrained type
  variable still takes ownership of the reference itself.\<close>
definition instance_local :: "ident \<Rightarrow> ty \<Rightarrow> ty option \<Rightarrow> expr infer" where
  "instance_local x raw want = do {
     t \<leftarrow> current_ty raw;
     case (t,want) of (TyRef _ Mut a,Some (TyRef _ mode b)) \<Rightarrow> do {
       unify_ty a b;
       let place = Expr (EUnOp OpDeref (Expr (EVar x) (Some t))) (Some a);
       annotate_i want (EBorrow mode place) (TyRef None mode a) }
     | _ \<Rightarrow> annotate_i want (EVar x) t }"

text \<open>The generated abort protocol builds a String from seven-bit
  characters. It never exposes its address. The empty item path tags the
  owned buffer, distinct from a borrowed string literal or user ADT.\<close>
abbreviation message_type where
  "message_type \<equiv> TyAdt (PathRef [] (Some [])) []"

text \<open>Primitive checked arithmetic is normalized only after name resolution
  and receiver checking. The internal method node carries its input type
  as a single type argument and the empty built-in target. The source
  resolver clears targets, so source calls cannot forge this marker.\<close>

type_synonym instance_visitor = "expr \<Rightarrow> ty option \<Rightarrow> expr infer"

definition integer_receiver :: "instance_visitor \<Rightarrow> expr \<Rightarrow> int_ty option \<Rightarrow> (expr \<times> int_ty) infer" where
  "integer_receiver visit obj tag = do {
     x \<leftarrow> visit obj (map_option TyInt tag);
     a \<leftarrow> lift_i (typeof_expr x); u \<leftarrow> current_ty a;
     case u of TyInt i \<Rightarrow> do { guard_i (i = I128 \<or> i = U128); pure_i (x,i) }
       | _ \<Rightarrow> lift_i None }"

definition integer_call :: "genv \<Rightarrow> instance_visitor \<Rightarrow> ty option \<Rightarrow> expr \<Rightarrow> sym_id \<Rightarrow>
    int_ty option \<Rightarrow> expr list \<Rightarrow> bool \<Rightarrow> expr infer" where
  "integer_call ge visit want obj n tag args unwrap = do {
     (x,i) \<leftarrow> integer_receiver visit obj tag;
     let op = name_text (symbols ge) n;
     let input = TyInt i;
     let finish = (\<lambda>ys. annotate_i want (EMethod x n [input] ys (Some [])));
     if unwrap then
       (if op \<in> {''checked_abs'',''checked_neg''} then do {
          guard_i (i = I128 \<and> args = []); finish [] input }
        else do {
          guard_i (op \<in> {''checked_add'',''checked_sub'',''checked_mul'',''checked_div''});
          ys \<leftarrow> expect_types visit args [input]; finish ys input })
     else if op = ''unsigned_abs'' then do {
        guard_i (i = I128 \<and> args = []); finish [] (TyInt U128) }
     else if op = ''checked_div'' then do {
        (path,_,_) \<leftarrow> lift_i (checked_option (symbols ge));
        ys \<leftarrow> expect_types visit args [input];
        finish ys (TyAdt (PathRef path (Some path)) [input]) }
     else do {
        guard_i (op = ''saturating_sub'' \<or> op = ''max'');
        ys \<leftarrow> expect_types visit args [input]; finish ys input } }"

definition from_primitive_path :: "genv \<Rightarrow> path_id \<Rightarrow> instance_visitor \<Rightarrow> ty option \<Rightarrow>
    path_id \<Rightarrow> expr list \<Rightarrow> bool \<Rightarrow> expr infer" where
  "from_primitive_path ge m visit want p args unwrap = do {
     guard_i (primitive_checked_op ge m p \<and> length p = 2 \<and> args \<noteq> []);
     tag \<leftarrow> lift_i (primitive_qualifier ge m p);
     integer_call ge visit want (hd args) (last p) (Some tag) (tl args) unwrap }"

definition integer_extract :: "genv \<Rightarrow> path_id \<Rightarrow> instance_visitor \<Rightarrow> ty option \<Rightarrow>
    expr \<Rightarrow> string \<Rightarrow> expr list \<Rightarrow> expr infer" where
  "integer_extract ge m visit want e terminal args =
   (let checked = (terminal = ''unwrap'' \<and> args = [] \<or> terminal = ''expect'' \<and>
         (case args of [Expr (ELit (LStr _)) _] \<Rightarrow> True | _ \<Rightarrow> False)) in
    case e of
      Expr (ECall (Expr (EPath (PathRef p (Some [])) []) _) [] xs) _ \<Rightarrow> do {
        guard_i checked; from_primitive_path ge m visit want p xs True }
    | Expr (EMethod obj n [] xs None) _ \<Rightarrow>
        (if name_text (symbols ge) n = ''try_into'' then do {
           guard_i (xs = [] \<and> (checked \<or> terminal = ''unwrap_or''));
           (x,i) \<leftarrow> integer_receiver visit obj None;
           t \<leftarrow> lift_i want; u \<leftarrow> current_ty t;
           guard_i (i = U128 \<and> u \<in> {TyInt I128,TyInt U32});
           ys \<leftarrow> (if checked then pure_i [] else expect_types visit args [u]);
           annotate_i want (EMethod x n [TyInt i] ys (Some [])) u }
         else do { guard_i checked; integer_call ge visit want obj n None xs True })
    | _ \<Rightarrow> lift_i None)"


text \<open>The generator emits constant byte arrays here. Check every byte,
  including its suffix and sign namespace, before forming a mathematical
  integer. No machine-sized intermediate is used.\<close>
fun number_byte :: "expr \<Rightarrow> int option" where
  "number_byte (Expr (ELit (LInt b tag)) _) =
      (if 0 \<le> b \<and> b < 256 \<and> (tag = None \<or> tag = Some U8) then Some b else None)"
| "number_byte _ = None"

definition number_bytes :: "genv \<Rightarrow> path_id \<Rightarrow> expr list \<Rightarrow> int option" where
  "number_bytes ge m args = (case args of
     [Expr (EPath (PathRef sign (Some [])) []) _,
      Expr (EBorrow Shared (Expr (EArray bs) _)) _] \<Rightarrow> do {
        ds \<leftarrow> ty_map_options number_byte bs;
        let z = foldl (\<lambda>x b. 256 * x + b) 0 ds;
        if num_external ge m sign [''Sign'',''Plus''] then Some z
        else if num_external ge m sign [''Sign'',''Minus''] then Some (-z)
        else if num_external ge m sign [''Sign'',''NoSign''] then Some 0 else None }
     | _ \<Rightarrow> None)"

definition number_call_i :: "genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> instance_visitor \<Rightarrow>
    expr list \<Rightarrow> ty option \<Rightarrow> expr infer" where
  "number_call_i ge m p visit args want = (
     if num_external ge m p [''BigInt'',''from_bytes_be''] then do {
        z \<leftarrow> lift_i (number_bytes ge m args); annotate_i want (ELit (LInt z None)) TyBigInt }
     else case args of [a] \<Rightarrow> do {
        t \<leftarrow> lift_i (associated_number ge m (butlast p)); guard_i (t \<noteq> TyBigInt);
        x \<leftarrow> visit a (Some TyBigInt);
        annotate_i want (EMethod x (last p) [TyBigInt] [] (Some [])) t }
      | _ \<Rightarrow> lift_i None)"

definition protocol_call :: "genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow>
  (expr \<Rightarrow> ty option \<Rightarrow> expr infer) \<Rightarrow> expr list \<Rightarrow> ty option \<Rightarrow> expr infer" where
  "protocol_call ge m p visit args want = (
     if number_factory ge m p then number_call_i ge m p visit args want
     else if primitive_checked_op ge m p then from_primitive_path ge m visit want p args False
     else if standard_path ge m p [''std'',''string'',''String'',''from''] False then
       (case args of [Expr (ELit (LStr bs)) _] \<Rightarrow> annotate_i want (ELit (LStr bs)) message_type
        | _ \<Rightarrow> lift_i None)
     else case args of
     [] \<Rightarrow> do { guard_i (standard_path ge m p [''std'',''string'',''String'',''new''] False);
       annotate_i want (ELit (LStr [])) message_type }
   | [a] \<Rightarrow> (if path_names (symbols ge) p = [''char'',''from''] then do {
        x \<leftarrow> visit a (Some (TyInt U8)); expect_ty (TyInt U8) want; pure_i x }
      else do {
        guard_i (standard_path ge m p [''std'',''panic'',''panic_any''] False);
        x \<leftarrow> visit a (Some message_type);
        annotate_i want (EBlock (Body [SExpr x True] (Some (Expr (EPanic None) (Some TyNever))))) TyNever })
   | _ \<Rightarrow> lift_i None)"

text \<open>The byte slice iterator is consumed immediately. The accumulator
  type comes from the seed and both the callback and result must agree.\<close>
definition byte_fold_i :: "genv \<Rightarrow> instance_visitor \<Rightarrow> ty option \<Rightarrow> expr \<Rightarrow> sym_id \<Rightarrow> expr list \<Rightarrow> expr infer" where
  "byte_fold_i ge visit want it n args = (case (it,args) of
      (Expr (EMethod (Expr (EMethod source iter [] [] None) _) rev_id [] [] None) _,[init,step]) \<Rightarrow> do {
         guard_i (name_text (symbols ge) iter = ''iter'' \<and> name_text (symbols ge) rev_id = ''rev'');
         let byte = TyInt U8;
         let slice = TySlice byte;
         data \<leftarrow> visit source (Some (TyRef None Shared slice));
         x \<leftarrow> visit init want;
         raw \<leftarrow> lift_i (typeof_expr x); t \<leftarrow> current_ty raw;
         f \<leftarrow> visit step (Some (TyDynFn [t,TyRef None Shared byte] t));
         annotate_i want (EMethod data n [slice] [x,f] (Some [])) t }
    | _ \<Rightarrow> lift_i None)"


definition instance_node ::
  "ty_context \<Rightarrow> ty option \<Rightarrow> inference \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> ty \<Rightarrow> expr \<Rightarrow> ty option \<Rightarrow> expr infer" where
  "instance_node theta self prev ge m env ret exp want = (case exp of Expr node ann \<Rightarrow>
   (let norm = type_at ge m theta self; types = list_i (\<lambda>t. if t = TyInfer then fresh_ivar IKGeneral else lift_i (norm t));
        visit = infer_node_at prev ge m env ret; typ = lift_i \<circ> typeof_expr;
        finish = annotate_i want; body = (\<lambda>b. infer_body_at prev (enter_block ge m b) m env ret b (Some TyUnit))
    in case node of
      EVar (Global s p) \<Rightarrow> path_i ge (PathRef [s] (Some p)) [] want
    | EVar x \<Rightarrow> do { t \<leftarrow> lift_i (var_type ge env x); instance_local x t want }
    | EPath (PathRef p (Some [])) ts \<Rightarrow>
        (if primitive_max ge m p then do { guard_i (ts = []); finish (ELit (LInt (2^32 - 1) (Some U32))) (TyInt U32) }
         else if number_constant ge m p then do {
            guard_i (ts = [] \<and> name_text (symbols ge) (last p) = ''ZERO'');
            t \<leftarrow> lift_i (if path_names (symbols ge) (butlast p) = [''Self''] then self
                        else associated_number ge m (butlast p));
            guard_i (wrapped_name ge t \<noteq> None); finish (ELit (LInt 0 None)) t }
         else if path_names (symbols ge) p = [''Self''] then do {
            guard_i (ts = []); u \<leftarrow> lift_i self;
            case u of TyAdt q us \<Rightarrow> path_i ge q us want | _ \<Rightarrow> lift_i None }
         else do {
            guard_i (standard_container ge m p CPhantom);
            t \<leftarrow> (case ts of [] \<Rightarrow> fresh_ivar IKGeneral | [a] \<Rightarrow> lift_i (norm a) | _ \<Rightarrow> lift_i None);
            finish (ELit LUnit) (TyPhantom t) })
    | EPath p ts \<Rightarrow> do { us \<leftarrow> types ts; path_i ge p us want }
    | ECall (Expr (EPath (PathRef p (Some [])) []) _) [] args \<Rightarrow>
        (if path_names (symbols ge) p = [''Self''] then do {
           g \<leftarrow> visit (Expr (EPath (PathRef p (Some [])) []) None) None;
           a \<leftarrow> typ g; (ts,t) \<leftarrow> lift_i (callable_ty a);
           xs \<leftarrow> expect_types visit args ts; finish (ECall g [] xs) t }
         else protocol_call ge m p visit args want)
    | EMethod e n [] args None \<Rightarrow>
        (let op = name_text (symbols ge) n in
           if op = ''abs'' \<and> bigint_module ge = Some m then do {
             guard_i (args = []); x \<leftarrow> visit e (Some TyBigInt);
             finish (EMethod x n [TyBigInt] [] (Some [])) TyBigInt }
           else if op = ''fold'' then byte_fold_i ge visit want e n args
           else if op \<in> {''unwrap'',''expect'',''unwrap_or''} then integer_extract ge m visit want e op args
           else if op \<in> {''checked_div'',''max'',''unsigned_abs'',''saturating_sub''}
             then integer_call ge visit want e n None args False
           else if op = ''push'' then do {
             x \<leftarrow> visit e (Some message_type); defer_write True env x;
             ys \<leftarrow> expect_types visit args [TyInt U8]; finish (EMethod x n [] ys (Some [])) TyUnit }
           else infer_node prev ge m env ret exp want)
    | ECall f [] args \<Rightarrow> do {
         g \<leftarrow> visit f None; a \<leftarrow> typ g; u \<leftarrow> current_ty a; (ts,t) \<leftarrow> lift_i (callable_ty u);
         expect_ty t want; xs \<leftarrow> expect_types visit args ts; finish (ECall g [] xs) t }
    | ETraitCall tr raw n params args \<Rightarrow> do {
         receiver \<leftarrow> lift_i (norm raw);
         sig \<leftarrow> lift_i (trait_signature ge tr n);
         actual \<leftarrow> types params;
         ds \<leftarrow> instantiate_i (case sig of FnSig _ gs _ _ _ \<Rightarrow> gs) actual;
         u \<leftarrow> lift_i (signature_at ge (butlast tr) ds (Some receiver) sig);
         (ts,t) \<leftarrow> lift_i (callable_ty u); expect_ty t want;
         xs \<leftarrow> expect_types visit args ts; finish (ETraitCall tr receiver n (map snd ds) xs) t }
    | ECtor p ts args \<Rightarrow> do { q \<leftarrow> lift_i (resolved_path p); ys \<leftarrow> types ts;
         (fs,us,t,vs) \<leftarrow> ctor_i ge q ys; guard_i (ctor_pat_shape fs (Some (replicate (length args) PWild)));
         xs \<leftarrow> expect_types visit args us; finish (ECtor p vs xs) t }
    | EStruct p ts fs \<Rightarrow> do { q \<leftarrow> lift_i (resolved_path p); ys \<leftarrow> types ts;
         (fields,us,t,vs) \<leftarrow> ctor_i ge q ys; case fields of FNamed gs \<Rightarrow> do {
           guard_i (distinct (map fst fs) \<and> length fs = length gs);
           xs \<leftarrow> list_i (\<lambda>(n,e). do { u \<leftarrow> lift_i (map_of (zip (map (fst \<circ> snd) gs) us) n);
                  x \<leftarrow> visit e (Some u); pure_i (n,x) }) fs; finish (EStruct p vs xs) t }
          | _ \<Rightarrow> lift_i None }
    | EClosure mv args rt e \<Rightarrow> closure_i prev ge m env norm mv args rt e want
    | ECast e raw \<Rightarrow> do { t \<leftarrow> lift_i (norm raw);
         if integer_ty t then do {
           x \<leftarrow> visit e (if cast_literal_hint (Suc (size e)) e then Some t else None);
           a \<leftarrow> typ x; defer_i (ObCast a t); finish (ECast x t) t }
         else do { guard_i (callable_ty t \<noteq> None);
           x \<leftarrow> visit e (Some t); finish (ECast x t) t } }
    | EIdentity p ts e \<Rightarrow> do { us \<leftarrow> types ts; guard_i (length us \<le> 1);
         let target = (case us of [t] \<Rightarrow> Some t | _ \<Rightarrow> want);
         x \<leftarrow> visit e target; t \<leftarrow> typ x;
         finish (EIdentity p us x) (case_option t id target) }
    | EBorrow mode e \<Rightarrow> (case want of Some (TyRef _ target (TySlice t)) \<Rightarrow> do {
         guard_i (mode = target); x \<leftarrow> visit e None; a \<leftarrow> typ x; u \<leftarrow> current_ty a;
         elem \<leftarrow> lift_i (index_ty u); unify_ty elem t;
         finish (EBorrow mode x) (TyRef None mode (TySlice t)) }
       | _ \<Rightarrow> infer_node prev ge m env ret exp want)
    | EArray es \<Rightarrow> do { u \<leftarrow> fresh_ivar IKGeneral; let arr = TyArray u (length es);
         expect_ty arr want; xs \<leftarrow> list_i (\<lambda>e. visit e (Some u)) es; finish (EArray xs) arr }
    | EIndex e i \<Rightarrow> do { x \<leftarrow> visit e None; a \<leftarrow> typ x; u \<leftarrow> current_ty a; t \<leftarrow> lift_i (index_ty u);
         ix \<leftarrow> visit i (Some (TyInt Usize)); finish (EIndex x ix) t }
    | ELit (LStr bs) \<Rightarrow> finish node (TyRef None Shared TyStr)
    | ELit (LByteStr bs) \<Rightarrow> (case want of
          Some (TyRef _ Shared (TySlice (TyInt U8))) \<Rightarrow> finish node (TyRef None Shared (TySlice (TyInt U8)))
        | _ \<Rightarrow> finish node (TyRef None Shared (TyArray (TyInt U8) (length bs))))
    | EIfLetChain cs b alt \<Rightarrow> do {
         (ys,env') \<leftarrow> infer_conditions prev ge m env ret cs;
         (b',u) \<leftarrow> infer_body_at prev (enter_block ge m b) m env' ret b (if alt = None then Some TyUnit else want);
         y \<leftarrow> opt_i (\<lambda>e. visit e want) alt;
         v \<leftarrow> (case y of None \<Rightarrow> pure_i TyUnit | Some e \<Rightarrow> typ e);
         t \<leftarrow> join_branches [u,v]; finish (EIfLetChain ys b' y) t }
    | ELoop b \<Rightarrow> do { (b',u) \<leftarrow> body b; coerce_ty u TyUnit;
         finish (ELoop b') (if direct_break b \<or> list_ex id (fold_blk has_exit b) then TyUnit else TyNever) }
    | EWhile c b \<Rightarrow> do { x \<leftarrow> visit c (Some TyBool); (b',u) \<leftarrow> body b;
         coerce_ty u TyUnit; finish (EWhile x b') TyUnit }
    | _ \<Rightarrow> infer_node prev ge m env ret exp want))"

text \<open>Type witnesses are distinct from value-level children. This operation
  does not perform lookup, choose a new method, or insert a new reborrow.\<close>
fun map_use_types :: "(ty \<Rightarrow> ty) \<Rightarrow> expr \<Rightarrow> expr" where
  "map_use_types f (Expr node ann) = Expr
    (case node of EPath p ts \<Rightarrow> EPath p (map f ts)
      | ETraitCall tr t n ts args \<Rightarrow> ETraitCall tr (f t) n (map f ts) args
      | ECtor p ts es \<Rightarrow> ECtor p (map f ts) es | EStruct p ts fs \<Rightarrow> EStruct p (map f ts) fs
      | EIdentity p ts e \<Rightarrow> EIdentity p (map f ts) e
      | ECast e t \<Rightarrow> ECast e (f t)
      | EClosure mv args ret e \<Rightarrow> EClosure mv (map (map_prod id (map_option f)) args) (map_option f ret) e
      | _ \<Rightarrow> node) (map_option f ann)"

text \<open>The reserved empty method target cannot be supplied by source
  syntax. Mark overloaded operators after unification, keeping both typed
  operands. Their comparison borrows its operands, unlike arithmetic.\<close>

fun number_operand :: "ty option \<Rightarrow> bool" where
  "number_operand (Some TyBigInt) = True"
| "number_operand (Some (TyAdt _ [])) = True"
| "number_operand (Some (TyRef _ Shared TyBigInt)) = True"
| "number_operand _ = False"

definition mark_overload :: "expr \<Rightarrow> expr" where
  "mark_overload e = (case e of Expr node ann \<Rightarrow>
     (let operand = (case node of ELit (LInt _ None) \<Rightarrow> ann | EBinOp _ l _ \<Rightarrow> typeof_expr l
             | EUnOp op x \<Rightarrow> (if op = OpDeref then None else typeof_expr x) | _ \<Rightarrow> None)
      in if number_operand operand then Expr (EMethod e 0 [TyBigInt,TyBigInt] [] (Some [])) ann
         else e))"

definition fill_instance :: "istate \<Rightarrow> expr \<Rightarrow> expr" where
  "fill_instance s = mark_overload \<circ> map_use_types (resolve_ivar s)"

fun checked_node :: "genv \<Rightarrow> expr \<Rightarrow> bool list \<Rightarrow> bool" where
  "checked_node ge (Expr node ann) children = (list_all id children \<and>
    (case ann of None \<Rightarrow> False | Some t \<Rightarrow> ground_type t \<and> (case node of
      EPath path us \<Rightarrow> (list_all ground_type us \<and>
         (case Option.bind (resolved_path path) (function_context ge) of
            Some (scope,m,FnDecl _ _ (FnSig n gs args rt ws) _) \<Rightarrow>
              (case type_args gs us of None \<Rightarrow> False | Some theta \<Rightarrow>
                  allowed_signature scope m theta (Option.bind (resolved_path path) (inherent_self scope)) (FnSig n gs args rt ws))
          | None \<Rightarrow> True))
    | ETraitCall tr a n us xs \<Rightarrow> ground_type a \<and> list_all ground_type us \<and> method_available ge tr a n us
    | EIdentity _ us _ \<Rightarrow> list_all ground_type us
    | ECtor _ us _ \<Rightarrow> list_all ground_type us
    | EStruct _ us _ \<Rightarrow> list_all ground_type us
    | EClosure _ args rt _ \<Rightarrow> list_all (\<lambda>(_,a). case_option False ground_type a) args \<and> case_option False ground_type rt
    | _ \<Rightarrow> True)))"

type_synonym checked_body = "(pat \<times> ty) list \<times> ty \<times> blk"

text \<open>Keep post-inference checks with the scope of each use. A fold at
  the end with just the outer scope cannot find functions in nested blocks.
  Each local item has a separate inference state, never its parent's variables.\<close>
definition record_instance :: "genv \<Rightarrow> expr infer \<Rightarrow> expr infer" where
  "record_instance ge action = do {
     x \<leftarrow> action;
     Infer (\<lambda>s. Some (x,s\<lparr>instance_checks := (ge,x) # instance_checks s\<rparr>)) }"

definition finish_instance :: "genv \<Rightarrow> istate \<Rightarrow> istate option" where
  "finish_instance scope s = do {
     final \<leftarrow> finish_inference scope s;
     if list_all (\<lambda>(ge,x). checked_node ge (fill_instance final x) []) (instance_checks final)
     then Some final else None }"

fun infer_resolved :: "inference \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty_context \<Rightarrow>
   ty option \<Rightarrow> fn_decl \<Rightarrow> ((pat \<times> ty) list \<times> ty \<times> blk \<times> istate) option" where
  "infer_resolved engine ge m theta self (FnDecl attrs vis (FnSig n gs args rt ws) body) =
    (let sig = FnSig n gs args rt ws in if allowed_signature ge m theta self sig then do {
       shape \<leftarrow> signature_at ge m theta self sig;
       (ts,ret) \<leftarrow> callable_ty shape;
       let params = zip (map fst args) ts; let scope = enter_block ge m body;
       env \<leftarrow> ty_map_options (\<lambda>(p,t). pattern_types ge p t) params;
       ((block,u),s) \<leftarrow> run_infer (do {
          (block,t) \<leftarrow> infer_body_at engine scope m (concat env) ret body (Some ret);
          coerce_ty t ret; pure_i (block,t) }) empty_istate;
       final \<leftarrow> finish_instance scope s;
       if ground_type shape then Some (params,ret,block,final) else None }
     else None)"

text \<open>Use the same inference engine for rigid definitions and concrete
  instances. The impl parameters and method parameters share one context.
  Nested function items get a fresh context, including fresh assumptions.\<close>
fun infer_template :: "(ty_context \<Rightarrow> ty option \<Rightarrow> inference) \<Rightarrow> genv \<Rightarrow>
    path_id \<Rightarrow> gparam list \<Rightarrow> wpred list \<Rightarrow> ty option \<Rightarrow> fn_decl \<Rightarrow> ((pat \<times> ty) list \<times> ty \<times> blk \<times> istate) option" where
  "infer_template engine ge m params predicates owner (FnDecl a v (FnSig n gs args rt ws) b) = do {
     theta \<leftarrow> rigid_params ge (params @ gs);
     self \<leftarrow> (case owner of None \<Rightarrow> Some None | Some t \<Rightarrow> map_option Some (type_at ge m theta None t));
     scope \<leftarrow> definition_scope ge m theta self (params @ gs) (predicates @ ws);
     infer_resolved (engine theta self) scope m theta self (FnDecl a v (FnSig n gs args rt ws) b) }"

definition check_template where
  "check_template engine ge m params predicates owner f = do {
     (ps,r,b,final) \<leftarrow> infer_template engine ge m params predicates owner f;
     Some (ps,r,map_blk (fill_instance final) b) }"

text \<open>A closed local item keeps its typed body. For a generic item
  check the body here but keep its resolved template for instantiation.
  Delay construction of the fresh checker until a local item is encountered
  to avoid exponential expansion in strict evaluation.\<close>
fun local_template :: "(ty_context \<Rightarrow> ty option \<Rightarrow> inference) \<Rightarrow> inference \<Rightarrow>
    genv \<Rightarrow> path_id \<Rightarrow> fn_decl \<Rightarrow> fn_decl option" where
  "local_template engine outer ge m (FnDecl a v (FnSig n gs args rt ws) b) = do {
      let sig = FnSig n gs args rt ws; let decl = FnDecl a v sig b;
      (_,_,body) \<leftarrow> check_template engine ge m [] [] None decl;
      Some (if formal_ids gs = [] then FnDecl a v sig body else decl) }"

primrec inference_at_depth :: "nat \<Rightarrow> ty_context \<Rightarrow> ty option \<Rightarrow> inference" where
  "inference_at_depth 0 = (\<lambda>theta self. inference_fuel 0)"
| "inference_at_depth (Suc k) = (\<lambda>theta self.
     let prev = inference_at_depth k theta self in
       \<lparr>infer_node_at = (\<lambda>ge m env ret e want. record_instance ge (instance_node theta self prev ge m env ret e want)),
        infer_body_at = infer_body_with True (local_template (\<lambda>env owner. inference_at_depth k env owner))
            (\<lambda>ge m. type_at ge m theta self) prev\<rparr>)"

abbreviation instance_inference where
  "instance_inference theta self fuel \<equiv> inference_at_depth fuel theta self"

text \<open>Resolve lexical bindings independently of any type arguments.
  This pass checks name and pattern resolution, duplicate parameters and
  the identity of captured locals. Concrete signature, trait and body
  obligations belong to check_specialization, after selection of an instance.\<close>
fun resolve_template :: "genv \<Rightarrow> path_id \<Rightarrow> fn_decl \<Rightarrow> fn_decl option" where
  "resolve_template ge m (FnDecl attrs vis (FnSig n gs args rt ws) b) =
     (let f = FnDecl attrs vis (FnSig n gs args rt ws) b in
       if distinct (formal_ids gs) then map_option fst
         (run_fresh (resolve_function (ge\<lparr>late_types := True\<rparr>) m f) 0)
       else None)"

definition template_engine :: "fn_decl \<Rightarrow> ty_context \<Rightarrow> ty option \<Rightarrow> inference" where
  "template_engine f = (case f of FnDecl _ _ _ b \<Rightarrow> inference_at_depth (Suc (2 * size b + 2)))"

definition check_definition :: "genv \<Rightarrow> path_id \<Rightarrow> gparam list \<Rightarrow> wpred list \<Rightarrow>
    ty option \<Rightarrow> fn_decl \<Rightarrow> checked_body option" where
  "check_definition ge m params predicates owner f = do {
     decl \<leftarrow> resolve_template ge m f;
     check_template (template_engine decl) ge m params predicates owner decl }"

text \<open>For a generic impl, check the correspondence with the trait
  at the rigid head, including the supertrait obligations. A signature
  that happens to agree only at one concrete type is insufficient.\<close>
fun check_method_definition :: "genv \<Rightarrow> path_id \<Rightarrow> gparam list \<Rightarrow>
    wpred list \<Rightarrow> trait_id \<Rightarrow> ty \<Rightarrow> fn_decl \<Rightarrow> checked_body option" where
  "check_method_definition ge m gs ws tr head (FnDecl a v (FnSig n ds args rt ps) b) = do {
     let f = FnDecl a v (FnSig n ds args rt ps) b;
     theta \<leftarrow> rigid_params ge (gs @ ds);
     t \<leftarrow> type_at ge m theta None head;
     scope \<leftarrow> definition_scope ge m theta (Some t) (gs @ ds) (ws @ ps);
     ts \<leftarrow> ty_map_options (map_of theta) (formal_ids ds);
     (q,_,g) \<leftarrow> method_instance scope tr t n ts;
     if m = q \<and> f = g then check_definition ge m gs ws (Some head) f else None }"

definition valid_impl_head :: "genv \<Rightarrow> path_id \<Rightarrow> gparam list \<Rightarrow>
    wpred list \<Rightarrow> trait_id \<Rightarrow> ty \<Rightarrow> bool" where
  "valid_impl_head ge m gs ws tr head = (Some True = do {
     theta \<leftarrow> rigid_params ge gs;
     t \<leftarrow> type_at ge m theta None head;
     scope \<leftarrow> definition_scope ge m theta (Some t) gs ws;
     Some (admissible scope (Some [(tr,t)])) })"

fun check_library_impl :: "genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> item list \<Rightarrow> bool" where
  "check_library_impl ge m head fs = (bigint_module ge = Some m \<and>
     (case impl_functions fs of [f] \<Rightarrow> check_definition ge m [] [] (Some head) f \<noteq> None | _ \<Rightarrow> False))"

fun check_impl_definitions :: "genv \<Rightarrow> (path_id \<times> item) \<Rightarrow> bool" where
  "check_impl_definitions ge (m,IImpl _ gs (Some (TyAdt name [])) head ws fs) =
     (case lookup_path ge (trait_table ge) m (written_path name) of None \<Rightarrow> check_library_impl ge m head fs | Some tr \<Rightarrow>
        list_all is_method fs \<and> valid_impl_head ge m gs ws tr head \<and>
        list_all (\<lambda>f. check_method_definition ge m gs ws tr head f \<noteq> None) (impl_functions fs))"
| "check_impl_definitions ge (m,IImpl _ [] (Some _) head [] fs) = check_library_impl ge m head fs"
| "check_impl_definitions ge _ = False"

definition check_definitions :: "genv \<Rightarrow> bool" where
  "check_definitions ge = (given_bounds ge = [] \<and>
     list_all (\<lambda>(p,f). check_definition ge (fn_module ge p) [] [] (inherent_self ge p) f \<noteq> None) (fn_table ge)
     \<and> list_all (check_impl_definitions ge) (impl_table ge))"

section \<open>Demand-driven specialization of a checked definition\<close>

text \<open>A rigid parameter is an unforgeable path constructed by rigid_params.
  Substitution is simultaneous. Do not reinterpret a concrete argument in the
  callee's namespace. Self was resolved to the impl head in infer_template.\<close>
type_synonym type_substitution = "(ty \<times> ty) list"

fun spec_ty :: "type_substitution \<Rightarrow> ty \<Rightarrow> ty" where
  "spec_ty rho (TyAdt p []) = case_option (TyAdt p []) id (map_of rho (TyAdt p []))"
| "spec_ty rho (TyAdt p (t#ts)) = TyAdt p (spec_ty rho t # map (spec_ty rho) ts)"
| "spec_ty rho (TyTuple ts) = TyTuple (map (spec_ty rho) ts)"
| "spec_ty rho (TyRef l m t) = TyRef l m (spec_ty rho t)"
| "spec_ty rho (TyBox t) = TyBox (spec_ty rho t)"
| "spec_ty rho (TyRc t) = TyRc (spec_ty rho t)"
| "spec_ty rho (TySlice t) = TySlice (spec_ty rho t)"
| "spec_ty rho (TyArray t n) = TyArray (spec_ty rho t) n"
| "spec_ty rho (TyPhantom t) = TyPhantom (spec_ty rho t)"
| "spec_ty rho (TyDynFn ts t) = TyDynFn (map (spec_ty rho) ts) (spec_ty rho t)"
| "spec_ty rho t = t"

text \<open>map_blk visits expressions but leaves statement annotations intact.
  Each block therefore maps its own let headers exactly once. Nested generic
  items are still source templates (no enclosing rigid paths); a local item
  cannot capture its parent's type variables.\<close>
fun spec_headers :: "type_substitution \<Rightarrow> blk \<Rightarrow> blk" where
  "spec_headers rho (Body ss e) = Body (map (\<lambda>s. case s of
      SLet p a x \<Rightarrow> SLet p (map_option (spec_ty rho) a) x | _ \<Rightarrow> s) ss) e"

fun spec_node :: "type_substitution \<Rightarrow> expr \<Rightarrow> expr" where
  "spec_node rho (Expr node ann) = (let h = spec_headers rho in
    map_use_types (spec_ty rho) (Expr (case node of
       EBlock b \<Rightarrow> EBlock (h b)
     | EIf c b e \<Rightarrow> EIf c (h b) e
     | EIfLet p x b e \<Rightarrow> EIfLet p x (h b) e
     | EIfLetChain cs b e \<Rightarrow> EIfLetChain cs (h b) e
     | ELoop b \<Rightarrow> ELoop (h b)
     | EWhile x b \<Rightarrow> EWhile x (h b)
     | _ \<Rightarrow> node) ann))"

definition spec_block where
  "spec_block rho b = map_blk (spec_node rho) (spec_headers rho b)"

text \<open>The typed template stores the inference substitution separately.
  Specialize both halves before filling the annotations. Check each use in
  its original lexical scope without the abstract definition assumptions.\<close>
definition spec_state where
  "spec_state rho s = s\<lparr>
     ivar_subst := map (map_prod id (spec_ty rho)) (ivar_subst s),
     instance_checks := map (\<lambda>(scope,x). (scope\<lparr>given_bounds := []\<rparr>,spec_node rho x))
        (instance_checks s)\<rparr>"

fun specialize :: "genv \<Rightarrow> path_id \<Rightarrow> gparam list \<Rightarrow> wpred list \<Rightarrow> ty option \<Rightarrow>
    ty_context \<Rightarrow> ty option \<Rightarrow> fn_decl \<Rightarrow> (blk \<times> istate) option" where
  "specialize ge m outer bounds owner theta self (FnDecl a v (FnSig n gs args rt ws) b) =
    (let f = FnDecl a v (FnSig n gs args rt ws) b in
       if theta = [] then do {
         (_,_,block,s) \<leftarrow> infer_resolved (template_engine f [] self) ge m [] self f;
         Some (block,s) }
       else do {
         rigid \<leftarrow> rigid_params ge (outer @ gs);
         actual \<leftarrow> ty_map_options (map_of theta) (map fst rigid);
         let rho = zip (map snd rigid) actual;
         (ps,r,block,s) \<leftarrow> infer_template (template_engine f) ge m outer bounds owner f;
         shape \<leftarrow> signature_at ge m theta self (FnSig n gs args rt ws);
         if shape = spec_ty rho (TyDynFn (map snd ps) r)
         then Some (spec_block rho block,spec_state rho s) else None })"

fun check_specialization :: "genv \<Rightarrow> path_id \<Rightarrow> gparam list \<Rightarrow> wpred list \<Rightarrow> ty option \<Rightarrow>
    ty_context \<Rightarrow> ty option \<Rightarrow> fn_decl \<Rightarrow> checked_body option" where
  "check_specialization ge m outer bounds owner theta self (FnDecl a v sig b) =
     (if given_bounds ge = [] \<and> allowed_signature ge m theta self sig then do {
       shape \<leftarrow> signature_at ge m theta self sig;
       (ts,r) \<leftarrow> callable_ty shape;
       (block,final) \<leftarrow> specialize ge m outer bounds owner theta self (FnDecl a v sig b);
       let args = (case sig of FnSig _ _ args _ _ \<Rightarrow> args);
       if ground_type shape \<and> list_all (\<lambda>(scope,x). checked_node scope (fill_instance final x) []) (instance_checks final)
       then Some (zip (map fst args) ts,r,map_blk (fill_instance final) block) else None }
      else None)"

definition check_instance :: "genv \<Rightarrow> path_id \<Rightarrow> ty_context \<Rightarrow> ty option \<Rightarrow> fn_decl \<Rightarrow> checked_body option" where
  "check_instance original m theta self f = do {
     decl \<leftarrow> resolve_template original m f;
     check_specialization (original\<lparr>late_types := True\<rparr>) m [] [] self theta self decl }"

definition check_method_instance where
  "check_method_instance ge tr t m theta f = do {
     (q,base,gs,ws,head,fs) \<leftarrow> select_impl ge tr t;
     decl \<leftarrow> resolve_template ge m f;
     if q = m \<and> list_all (\<lambda>(i,u). map_of theta i = Some u) base
     then check_specialization (ge\<lparr>late_types := True\<rparr>) m gs ws (Some head) theta (Some t) decl
     else None }"

definition prepare_instance ::
  "genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> (genv \<times> path_id \<times> ty_context \<times> checked_body) option" where
  "prepare_instance ge p ts = do { (scope,m,f) \<leftarrow> function_context ge p;
     case f of FnDecl _ _ (FnSig _ gs _ _ _) _ \<Rightarrow> do {
       theta \<leftarrow> type_args gs ts;
       body \<leftarrow> (if is_block_path ge p then (case f of FnDecl _ _ sig b \<Rightarrow>
          if formal_ids gs = [] then do {
            shape \<leftarrow> signature_at scope m theta None sig; (us,ret) \<leftarrow> callable_ty shape;
            let args = (case sig of FnSig _ _ args _ _ \<Rightarrow> args);
            Some (zip (map fst args) us,ret,b) }
          else check_specialization scope m [] [] None theta None f)
         else check_instance scope m theta (inherent_self scope p) f);
       Some (scope,m,theta,body) } }"

end
