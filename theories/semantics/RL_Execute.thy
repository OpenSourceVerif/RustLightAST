theory RL_Execute
  imports "../elab/RL_Check_Instance" RL_Semantics
begin

section \<open>Place-based application\<close>

type_synonym capture_path = "ident \<times> member list"

fun projection_of :: "nat \<Rightarrow> expr \<Rightarrow> capture_path option" where
  "projection_of fuel (Expr node ann) = (case fuel of 0 \<Rightarrow> None | Suc k \<Rightarrow>
     (case node of EVar (Local n i) \<Rightarrow> Some (Local n i,[])
      | EField base f \<Rightarrow> (if (case typeof_expr base of Some (TyTuple _) \<Rightarrow> True
                       | Some (TyAdt _ _) \<Rightarrow> True | _ \<Rightarrow> False)
        then map_option (\<lambda>(x,fs). (x,fs @ [f])) (projection_of k base) else None)
      | _ \<Rightarrow> None))"

definition projection where "projection e = projection_of (Suc (size e)) e"

definition demands :: "expr \<Rightarrow> (capture_path \<times> ty) list list \<Rightarrow> (capture_path \<times> ty) list" where
  "demands e children = (case (projection e,typeof_expr e) of
      (Some key,Some t) \<Rightarrow> [(key,t)] | _ \<Rightarrow> concat children)"

text \<open>Drop descendant requests when their ancestor is itself required.
  Order is the order of first use. Dereferences form a capture boundary.\<close>
definition capture_paths :: "ident list \<Rightarrow> expr \<Rightarrow> (capture_path \<times> ty) list" where
  "capture_paths free body = (let paths = remdups (filter (\<lambda>((x,fs),t). x \<in> set free)
         (fold_expr demands body))
     in filter (\<lambda>((x,fs),t). \<not> list_ex (\<lambda>((y,gs),u).
          x = y \<and> length gs < length fs \<and> take (length gs) fs = gs) paths) paths)"

definition rename_capture :: "(capture_path \<times> ident) list \<Rightarrow> expr \<Rightarrow> expr" where
  "rename_capture names e = (case Option.bind (projection e) (map_of names) of
     None \<Rightarrow> e | Some x \<Rightarrow> Expr (EVar x) (typeof_expr e))"

fun callable_copy :: "rval \<Rightarrow> bool" where
  "callable_copy (VFunction _) = True" | "callable_copy (VInstance _ _) = True"
| "callable_copy (VClosure (ClosureCode _ _ _ cp _ _) _) = cp"
| "callable_copy _ = False"

text \<open>The erased callable signature alone cannot decide Copy. A plain
  function item and a closure owning a Box may have the same signature.\<close>
fun transfer :: "genv \<Rightarrow> ty \<Rightarrow> place \<Rightarrow> rval action" where
  "transfer ge (TyDynFn _ _) p = do {
     v \<leftarrow> read_place p; if callable_copy v then pure_v v else move_place p }"
| "transfer ge t p = read_or_move ge t p"

text \<open>The type of a use determines whether evaluation of a local consumes it.
  Method receivers, borrowed operands and the callee of Fn are read as places.
  A write through a captured local needs exclusive access. Explicit move affects
  how storage is acquired, independently of how often the body can be called.\<close>

datatype capture_use = CaptureRead | CaptureWrite | CaptureTake

fun capture_uses :: "genv \<Rightarrow> expr \<Rightarrow> (ident \<times> capture_use) list list \<Rightarrow> (ident \<times> capture_use) list" where
  "capture_uses ge (Expr node ann) children = (let
     access = (\<lambda>e mode. case e of Expr (EVar x) _ \<Rightarrow> [(x,mode)] | _ \<Rightarrow> concat (take 1 children));
     rest = concat (drop 1 children)
   in case node of
       EVar x \<Rightarrow> [(x,if case_option False (copy_ty ge) ann then CaptureRead else CaptureTake)]
     | EMethod e _ _ _ _ \<Rightarrow> access e CaptureRead @ rest
     | EBorrow m e \<Rightarrow> access e (if m = Shared then CaptureRead else CaptureWrite)
     | EUnOp OpDeref e \<Rightarrow> access e
         (if case_option False (copy_ty ge) ann then CaptureRead else CaptureTake)
     | ECall f _ _ \<Rightarrow> access f CaptureRead @ rest
     | EAssign e _ \<Rightarrow> access e CaptureWrite @ rest
     | EAssignOp _ e _ \<Rightarrow> access e CaptureWrite @ rest
     | _ \<Rightarrow> concat children)"

definition capture_mode :: "bool \<Rightarrow> (ident \<times> capture_use) list \<Rightarrow> ident \<Rightarrow> mut option" where
  "capture_mode mv uses x = (if mv \<or> (x,CaptureTake) \<in> set uses then None
     else if (x,CaptureWrite) \<in> set uses then Some Mut else Some Shared)"

definition closure_value ::
  "genv \<Rightarrow> frame \<Rightarrow> bool \<Rightarrow> (pat \<times> ty option) list \<Rightarrow> ty option \<Rightarrow> expr \<Rightarrow> rval action" where
  "closure_value ge fr mv args rt body = (let
       free = remdups (fv_ekind (EClosure mv args rt body));
       paths = capture_paths free body;
       highest = fold max (map (\<lambda>(i,p). index_value i) (variables fr)) 0;
       start = Suc (highest + size body + size_list (size \<circ> fst) args)
    in do {
       params \<leftarrow> require_v (ty_map_options (\<lambda>(p,t). map_option (Pair p) t) args);
       names \<leftarrow> require_v (ty_map_options (\<lambda>(j,(key,t)). case key of (Local n uid,fs) \<Rightarrow>
         map_option (\<lambda>i. (key,Local n i)) (checked_index j) | _ \<Rightarrow> None) (List.enumerate start paths));
       let code = map_expr (rename_capture names) body;
       let uses = fold_expr (capture_uses ge) code;
       entries \<leftarrow> list_v (\<lambda>((key,t),(_,fresh)). case (key,fresh) of ((Local n uid,fs),Local _ field) \<Rightarrow> do {
         root \<leftarrow> require_v (map_of (variables fr) uid);
         let p = fold (\<lambda>f q. subplace q f) fs root;
         let mode = capture_mode mv uses fresh;
         v \<leftarrow> (case mode of None \<Rightarrow> transfer ge t p | Some m \<Rightarrow> pure_v (VRef m p));
         pure_v ((field,v),mode,(case mode of Some m \<Rightarrow> m = Shared | None \<Rightarrow> copy_ty ge t \<or> callable_copy v)) }
       | _ \<Rightarrow> emit ResStuck) (zip paths names);
       let cp = list_all (snd \<circ> snd) entries;
       let borrowed = [i. ((i,v),mode,_) \<leftarrow> entries, mode \<noteq> None];
       pure_v (VClosure (ClosureCode (lexical_module fr) (tenv fr) borrowed cp params code)
         (map fst entries)) })"

text \<open>Calling an Fn borrows the receiver. Its captured fields are places,
  never a new collection of owners for the duration of the call.\<close>
definition capture_places :: "place \<Rightarrow> ast_index list \<Rightarrow> (ast_index \<times> rval) list \<Rightarrow> venv option" where
  "capture_places p borrowed fs = ty_map_options (\<lambda>(i,v).
     if i \<notin> set borrowed then Some (i,subplace p (NamedField i))
     else case v of VRef _ q \<Rightarrow> Some (i,q) | _ \<Rightarrow> None) fs"

fun callable_place :: "nat \<Rightarrow> place \<Rightarrow> (place \<times> rval) action" where
  "callable_place fuel p = (case fuel of 0 \<Rightarrow> emit ResTimeout | Suc k \<Rightarrow> do {
     v \<leftarrow> read_place p;
     case pointer_place v of None \<Rightarrow> pure_v (p,v) | Some q \<Rightarrow> callable_place k q })"

definition bind_args :: "nat \<Rightarrow> genv \<Rightarrow> (pat \<times> ty) list \<Rightarrow> rval list \<Rightarrow> venv action" where
  "bind_args k ge params xs = (if length params \<noteq> length xs then emit ResStuck else do {
    groups \<leftarrow> list_v (\<lambda>((pat,t),x). do { p \<leftarrow> alloc_slot (Alive x); bind_value k ge pat t p }) (zip params xs);
    pure_v (concat groups) })"

definition run_body ::
  "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty_context \<Rightarrow> checked_body \<Rightarrow> rval list \<Rightarrow> rval action" where
  "run_body k prev ge m theta body xs = (case body of (params,ret,b) \<Rightarrow> finish_call (do {
     args \<leftarrow> bind_args k ge params xs;
     let fr = \<lparr>variables = args, lexical_module = m, tenv = theta\<rparr>;
     catch_return (eval_block_at prev (enter_block ge m b) fr b) }))"

definition invoke ::
  "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> rval list \<Rightarrow> rval action" where
  "invoke k prev ge p ts xs = (case function_context ge p of
     None \<Rightarrow> make_ctor ge p xs
   | Some _ \<Rightarrow> do {
       (scope,m,theta,body) \<leftarrow> require_v (prepare_instance ge p ts);
       run_body k prev scope m theta body xs })"

definition apply_value ::
  "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> place \<Rightarrow> rval \<Rightarrow> rval list \<Rightarrow> rval action" where
  "apply_value k prev ge p v xs = (case v of
     VFunction name \<Rightarrow> invoke k prev ge name [] xs
   | VInstance name ts \<Rightarrow> invoke k prev ge name ts xs
   | VClosure (ClosureCode m theta borrowed cp params body) fs \<Rightarrow> finish_call (do {
       captures \<leftarrow> require_v (capture_places p borrowed fs);
       args \<leftarrow> bind_args k ge params xs;
       let fr = \<lparr>variables = args @ captures, lexical_module = m, tenv = theta\<rparr>;
       catch_return (eval_expr_at prev ge fr body) })
   | _ \<Rightarrow> emit ResStuck)"

definition invoke_method ::
  "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> trait_id \<Rightarrow> ty \<Rightarrow> sym_id \<Rightarrow> ty list \<Rightarrow> rval list \<Rightarrow> rval action" where
  "invoke_method k prev ge tr t n ts xs = do {
    (m,theta,f) \<leftarrow> require_v (method_instance ge tr t n ts);
    let scope = ge\<lparr>block_functions := []\<rparr>;
    body \<leftarrow> require_v (check_instance scope m theta (Some t) f);
    run_body k prev scope m theta body xs }"

section \<open>Indexed places, constants and loop control\<close>

definition checked_index_place :: "nat \<Rightarrow> place \<Rightarrow> rval \<Rightarrow> place action" where
  "checked_index_place k p i = (case i of VInt Usize j \<Rightarrow> do {
     (q,v) \<leftarrow> callable_place k p;
     case v of VTuple xs \<Rightarrow>
        (if 0 \<le> j \<and> nat j < length xs then do {
           n \<leftarrow> require_v (checked_index (nat j)); pure_v (subplace q (TupleIdx n)) }
         else emit ResPanic)
     | VStr bs \<Rightarrow> (if 0 \<le> j \<and> nat j < length bs then
         alloc_slot (Alive (VInt U8 (int (unat (byte_word (bs ! nat j)))))) else emit ResPanic)
     | _ \<Rightarrow> emit ResStuck } | _ \<Rightarrow> emit ResStuck)"

definition runtime_place :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> expr \<Rightarrow> place action" where
  "runtime_place k prev ge fr e = (case e of Expr (EIndex a i) _ \<Rightarrow> do {
     p \<leftarrow> eval_place_at prev ge fr a; j \<leftarrow> eval_expr_at prev ge fr i; checked_index_place k p j }
   | _ \<Rightarrow> eval_place_step k prev ge fr e)"

definition run_loop_body :: "rval action \<Rightarrow> rval action \<Rightarrow> rval action" where
  "run_loop_body body again = Action (\<lambda>s. case run_action body s of
       (ResBreak,t) \<Rightarrow> (ResVal VUnit,t)
     | (ResContinue,t) \<Rightarrow> run_action again t
     | (ResVal VUnit,t) \<Rightarrow> run_action again t
     | (ResVal _,t) \<Rightarrow> (ResStuck,t)
     | other \<Rightarrow> other)"

definition const_expr :: "genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> expr \<Rightarrow> expr option" where
  "const_expr ge m raw e = do {
    t \<leftarrow> type_at ge m [] None raw;
    let fuel = Suc (2 * size e + 2);
    (x,_) \<leftarrow> run_fresh (resolve_expr fuel (ge\<lparr>late_types := True\<rparr>) m [] e) 0;
    (y,s) \<leftarrow> run_infer (infer_node_at (instance_inference [] None fuel) ge m [] t x (Some t)) empty_istate;
    final \<leftarrow> finish_inference ge s;
    let z = map_expr (fill_instance final) y;
    if fold_expr (checked_node ge) z then Some z else None }"

definition runtime_path :: "evaluator \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> rval action" where
  "runtime_path prev ge p ts = (let fn = (if ts = [] then VFunction p else VInstance p ts)
    in if function_context ge p \<noteq> None then pure_v fn else
      case map_of (const_table ge) p of Some (t,e) \<Rightarrow> do {
          let scope = ge\<lparr>block_functions := []\<rparr>;
          x \<leftarrow> require_v (const_expr scope (butlast p) t e);
          eval_expr_at prev scope (empty_frame\<lparr>lexical_module := butlast p\<rparr>) x }
        | None \<Rightarrow> (case map_of (ctor_table ge) p of Some (_,FUnit) \<Rightarrow> make_ctor ge p []
            | Some (_,FTuple _) \<Rightarrow> pure_v fn | _ \<Rightarrow> emit ResStuck))"

section \<open>Shared evaluator\<close>

fun run_conditions :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> (pat option \<times> expr) list \<Rightarrow> frame option action" where
  "run_conditions k prev ge fr [] = pure_v (Some fr)"
| "run_conditions k prev ge fr ((pat,e)#cs) = (case pat of
     None \<Rightarrow> do { v \<leftarrow> local_scope (eval_expr_at prev ge fr e);
       case v of VBool True \<Rightarrow> run_conditions k prev ge fr cs
         | VBool False \<Rightarrow> pure_v None | _ \<Rightarrow> emit ResStuck }
   | Some q \<Rightarrow> do {
       p \<leftarrow> eval_place_at prev ge fr e; t \<leftarrow> require_v (typeof_expr e);
       plan \<leftarrow> match_pattern k ge q t p;
       case plan of None \<Rightarrow> pure_v None | Some bs \<Rightarrow> do {
         env \<leftarrow> commit_bindings ge bs; run_conditions k prev ge (enter_scope fr env) cs } })"

definition runtime_expr :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> expr \<Rightarrow> rval action" where
  "runtime_expr k prev ge fr exp = (case exp of Expr node ann \<Rightarrow> (let
       sub = eval_expr_at prev ge fr; place = eval_place_at prev ge fr;
       block = (\<lambda>b. eval_block_at prev (enter_block ge (lexical_module fr) b) fr b);
       core = eval_expr_step k prev ge fr exp
     in do {
       t \<leftarrow> require_v ann;
       case node of
         EVar (Local n i) \<Rightarrow> do { p \<leftarrow> require_v (map_of (variables fr) i); transfer ge t p }
       | EPath path ts \<Rightarrow> do { p \<leftarrow> require_v (resolved_path path); runtime_path prev ge p ts }
       | ECtor path ts es \<Rightarrow> do { p \<leftarrow> require_v (resolved_path path); xs \<leftarrow> list_v sub es; make_ctor ge p xs }
       | EStruct path ts fs \<Rightarrow> do { p \<leftarrow> require_v (resolved_path path);
           xs \<leftarrow> list_v (\<lambda>(n,e). do { x \<leftarrow> sub e; pure_v (n,x) }) fs; pure_v (VStruct p xs) }
       | EClosure mv args rt body \<Rightarrow> closure_value ge fr mv args rt body
       | ECall f [] es \<Rightarrow> do {
           a \<leftarrow> place f; (p,v) \<leftarrow> callable_place k a; xs \<leftarrow> list_v sub es; apply_value k prev ge p v xs }
       | ETraitCall tr a n ts es \<Rightarrow> do { xs \<leftarrow> list_v sub es; invoke_method k prev ge tr a n ts xs }
       | ECast e u \<Rightarrow> (if callable_ty u \<noteq> None then sub e else core)
       | EIfLetChain cs b alt \<Rightarrow> do {
           result \<leftarrow> local_scope (do {
             scope \<leftarrow> run_conditions k prev ge fr cs;
             case scope of None \<Rightarrow> pure_v None | Some branch \<Rightarrow> do {
               v \<leftarrow> eval_block_at prev (enter_block ge (lexical_module fr) b) branch b; pure_v (Some v) } });
           case result of None \<Rightarrow> case_option (pure_v VUnit) sub alt | Some v \<Rightarrow> pure_v v }
       | ELoop b \<Rightarrow> run_loop_body (block b) (sub exp)
       | EWhile c b \<Rightarrow> do { test \<leftarrow> local_scope (sub c);
           case test of VBool False \<Rightarrow> pure_v VUnit
            | VBool True \<Rightarrow> run_loop_body (block b) (sub exp) | _ \<Rightarrow> emit ResStuck }
       | EArray es \<Rightarrow> do { xs \<leftarrow> list_v sub es; pure_v (VTuple xs) }
       | EIndex e i \<Rightarrow> do { p \<leftarrow> place exp; read_or_move ge t p }
       | ELit (LByteStr bs) \<Rightarrow> pure_v (VStr bs)
       | _ \<Rightarrow> core }))"

definition runtime_stmt :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> stmt \<Rightarrow> frame action" where
  "runtime_stmt k prev ge fr s = (case s of
     SBreak \<Rightarrow> emit ResBreak | SContinue \<Rightarrow> emit ResContinue
   | SLet (PVar mode (Local n i)) ann (Some e) \<Rightarrow>
       (case typeof_expr e of Some (TyDynFn ts u) \<Rightarrow> do {
          bs \<leftarrow> scoped (\<lambda>start vs. end_let False start (length vs)) (do {
            p \<leftarrow> eval_place_at prev ge fr e; v \<leftarrow> transfer ge (TyDynFn ts u) p;
            q \<leftarrow> alloc_slot (Alive v); pure_v [(i,q)] });
          pure_v (enter_scope fr bs) }
        | _ \<Rightarrow> eval_stmt_step k prev ge fr s)
   | SLet pat (Some raw) None \<Rightarrow> do {
        t \<leftarrow> require_v (type_at ge (lexical_module fr) (tenv fr) None raw);
        bs \<leftarrow> require_v (pattern_types ge pat t);
        slots \<leftarrow> list_v (\<lambda>(i,u). case i of Local _ uid \<Rightarrow> do {
          p \<leftarrow> alloc_slot Moved; pure_v (uid,p) } | _ \<Rightarrow> emit ResStuck) bs;
        pure_v (enter_scope fr slots) }
   | _ \<Rightarrow> eval_stmt_step k prev ge fr s)"

definition runtime_step :: "nat \<Rightarrow> evaluator \<Rightarrow> evaluator" where
  "runtime_step k prev = \<lparr>eval_expr_at = runtime_expr k prev, eval_place_at = runtime_place k prev,
    eval_block_at = eval_block_step k prev, eval_stmt_at = runtime_stmt k prev,
    eval_call_at = (\<lambda>ge p. invoke k prev ge p []), eval_arms_at = eval_arms_step k prev\<rparr>"

primrec runtime_fuel :: "nat \<Rightarrow> evaluator" where
  "runtime_fuel 0 = eval_fuel 0"
| "runtime_fuel (Suc k) = runtime_step k (runtime_fuel k)"

definition execute :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> rval list \<Rightarrow> rval action" where
  "execute fuel ge p ts xs = (case fuel of 0 \<Rightarrow> emit ResTimeout | Suc k \<Rightarrow>
     invoke k (runtime_fuel k) ge p ts xs)"

end
