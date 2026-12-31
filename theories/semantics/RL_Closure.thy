theory RL_Closure
  imports RL_Generic
begin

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

definition apply_value ::
  "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> place \<Rightarrow> rval \<Rightarrow> rval list \<Rightarrow> rval action" where
  "apply_value k prev ge p v xs = (case v of
     VFunction name \<Rightarrow> eval_call_at prev ge name [] xs
   | VInstance name ts \<Rightarrow> eval_call_at prev ge name ts xs
   | VClosure (ClosureCode m theta borrowed cp params body) fs \<Rightarrow> finish_call (do {
       captures \<leftarrow> require_v (capture_places p borrowed fs);
       args \<leftarrow> bind_args k ge params xs;
       let fr = \<lparr>variables = args @ captures, lexical_module = m, tenv = theta\<rparr>;
       catch_return (eval_expr_at prev ge fr body) })
   | _ \<Rightarrow> emit ResStuck)"

text \<open>A statically named item has no capture storage. Other callees
  are evaluated as places exactly once so that Fn can borrow its receiver.\<close>
fun item_callee :: "genv \<Rightarrow> expr \<Rightarrow> bool" where
  "item_callee ge (Expr (EVar (Global _ p)) _) = (function_context ge p \<noteq> None)"
| "item_callee ge (Expr (EPath (PathRef _ (Some p)) _) _) = (function_context ge p \<noteq> None)"
| "item_callee ge _ = False"

end
