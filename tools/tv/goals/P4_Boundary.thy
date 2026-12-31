theory P4_Boundary
  imports P4_Contract
begin

section \<open>Type and declaration boundaries, independent of execution\<close>

definition p4_adt :: "genv \<Rightarrow> string list \<Rightarrow> ty list \<Rightarrow> ty" where
  "p4_adt ge ns ts = (let p = p4_path ge ns in TyAdt (PathRef p (Some p)) ts)"

text \<open>Closed-world substitutions use canonical RustLight types. They need
  a declared head with the correct arity. Trait bounds are those of the
  public signature. Neither specialization nor any HOL relation occurs here.\<close>
fun p4_known :: "genv \<Rightarrow> ty \<Rightarrow> bool" where
  "p4_known ge (TyAdt p ts) = (case resolved_path p of None \<Rightarrow> False | Some q \<Rightarrow>
    written_path p = q \<and> (case map_of (adt_table ge) q of None \<Rightarrow> False | Some i \<Rightarrow>
    type_args (adt_formals i) ts \<noteq> None \<and> list_all id (map (p4_known ge) ts)))"
| "p4_known ge (TyBox t) = p4_known ge t"
| "p4_known ge (TyRc t) = p4_known ge t"
| "p4_known ge (TyRef _ _ t) = p4_known ge t"
| "p4_known ge (TyTuple ts) = list_all id (map (p4_known ge) ts)"
| "p4_known ge (TyArray u _) = p4_known ge u"
| "p4_known ge (TySlice u) = p4_known ge u"
| "p4_known ge (TyPhantom u) = p4_known ge u"
| "p4_known ge (TyDynFn ts t) = (list_all id (map (p4_known ge) ts) \<and> p4_known ge t)"
| "p4_known ge TyBigInt = (bigint_module ge \<noteq> None)"
| "p4_known ge t = ground_type t"

definition p4_admit :: "genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> bool" where
  "p4_admit ge p ts \<longleftrightarrow> list_all (p4_known ge) ts \<and>
   (\<exists>a n gs args rt ws b theta. map_of (fn_table ge) p =
       Some (FnDecl a Pub (FnSig n gs args rt ws) b) \<and>
       type_args gs ts = Some theta \<and>
       allowed_signature ge (fn_module ge p) theta None (FnSig n gs args rt ws))"

definition p4_admit_method :: "genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> sym_id \<Rightarrow> bool" where
  "p4_admit_method ge tr t n \<longleftrightarrow> p4_known ge t \<and> sized_type t \<and>
     admissible ge (Some [(tr,t)]) \<and>
     (\<exists>sig. trait_signature ge tr n = Some sig \<and> allowed_signature ge (butlast tr) [] (Some t) sig)"

definition p4_ready_method where
  "p4_ready_method ge tr t n \<longleftrightarrow> (\<exists>m theta f. method_instance ge tr t n [] = Some (m,theta,f) \<and>
    check_method_instance (ge\<lparr>block_functions := []\<rparr>) tr t m theta f \<noteq> None)"

section \<open>Rust values and their storage\<close>

definition p4_item where
  "p4_item ge ts u p us \<longleftrightarrow>
    (\<exists>a v n gs args rt ws b theta.
       map_of (fn_table ge) p = Some (FnDecl a v (FnSig n gs args rt ws) b) \<and>
       type_args gs us = Some theta \<and>
       allowed_signature ge (fn_module ge p) theta None (FnSig n gs args rt ws) \<and>
       signature_at ge (fn_module ge p) theta None (FnSig n gs args rt ws) = Some (TyDynFn ts u))"

fun p4_callable :: "genv \<Rightarrow> ty list \<Rightarrow> ty \<Rightarrow> rval \<Rightarrow> bool" where
  "p4_callable ge ts u (VClosure (ClosureCode m theta borrowed cp ps b) fs) =
    (map snd ps = ts \<and> typeof_expr b = Some u \<and> distinct (map fst fs) \<and>
     set borrowed \<subseteq> set (map fst fs) \<and> intact (VClosure (ClosureCode m theta borrowed cp ps b) fs))"
| "p4_callable ge ts u (VInstance p us) = p4_item ge ts u p us"
| "p4_callable ge ts u (VFunction p) = p4_item ge ts u p []"
| "p4_callable ge ts u _ = False"

inductive p4_typed :: "genv \<Rightarrow> memory \<Rightarrow> ty \<Rightarrow> rval \<Rightarrow> bool"
  and p4_typed_list :: "genv \<Rightarrow> memory \<Rightarrow> ty list \<Rightarrow> rval list \<Rightarrow> bool" where
  empty: "p4_typed_list ge s [] []"
| more: "p4_typed ge s t v \<Longrightarrow> p4_typed_list ge s ts vs \<Longrightarrow> p4_typed_list ge s (t#ts) (v#vs)"
| unit: "p4_typed ge s TyUnit VUnit"
| phantom: "p4_typed ge s (TyPhantom t) VUnit"
| boolean: "p4_typed ge s TyBool (VBool b)"
| machine: "low_int k \<le> i \<Longrightarrow> i \<le> high_int k \<Longrightarrow> p4_typed ge s (TyInt k) (VInt k i)"
| big: "p4_typed ge s TyBigInt (VBigInt i)"
| string: "p4_typed ge s TyStr (VStr bs)"
| bytes: "p4_typed ge s (TySlice (TyInt U8)) (VStr bs)"
| literal: "p4_typed ge s (TyArray (TyInt U8) (length bs)) (VStr bs)"
| slice: "p4_typed_list ge s (replicate (length vs) t) vs \<Longrightarrow>
    p4_typed ge s (TySlice t) (VTuple vs)"
| array: "p4_typed_list ge s (replicate n t) vs \<Longrightarrow> p4_typed ge s (TyArray t n) (VTuple vs)"
| tuple: "p4_typed_list ge s ts vs \<Longrightarrow> p4_typed ge s (TyTuple ts) (VTuple vs)"
| ctor: "applied_ctor ge q us = Some (fs,ts,TyAdt p us) \<Longrightarrow> resolved_path p = Some a \<Longrightarrow>
    p4_typed_list ge s ts vs \<Longrightarrow>
    (\<forall>xs. fs \<noteq> FNamed xs) \<Longrightarrow>
    (path_text (symbols ge) a = ''Rust_Source_BigInt::Nat'' \<longrightarrow>
      (\<exists>i. vs = [VBigInt i] \<and> 0 \<le> i)) \<Longrightarrow>
    p4_typed ge s (TyAdt p us) (VCtor a (last q) vs)"
| named: "applied_ctor ge q us = Some (FNamed fs,ts,TyAdt p us) \<Longrightarrow> resolved_path p = Some a \<Longrightarrow>
    map fst vs = map (fst \<circ> snd) fs \<Longrightarrow> p4_typed_list ge s ts (map snd vs) \<Longrightarrow>
    p4_typed ge s (TyAdt p us) (VStruct a vs)"
| box: "at_nat (heap_cells s) h = Some (BoxValue v) \<Longrightarrow> p4_typed ge s t v \<Longrightarrow>
    p4_typed ge s (TyBox t) (VBox h)"
| rc: "at_nat (heap_cells s) h = Some (RcValue (Suc n) v) \<Longrightarrow> p4_typed ge s t v \<Longrightarrow>
    p4_typed ge s (TyRc t) (VRc h)"
| borrow: "observes s p = ResVal v \<Longrightarrow> p4_typed ge s t v \<Longrightarrow>
    p4_typed ge s (TyRef l mode t) (VRef mode p)"
| callable: "p4_callable ge ts t v \<Longrightarrow> p4_typed ge s (TyDynFn ts t) v"

definition p4_runtime :: "genv \<Rightarrow> ty \<Rightarrow> shape" where
  "p4_runtime ge t s F v \<longleftrightarrow> F = {} \<and> p4_typed ge s t v"

fun p4_stack_owners where
  "p4_stack_owners (StackValue v) = owners v" | "p4_stack_owners _ = []"
fun p4_heap_owners where
  "p4_heap_owners (BoxValue v) = owners v" | "p4_heap_owners (RcValue _ v) = owners v"
| "p4_heap_owners _ = []"

definition p4_edges where
  "p4_edges v = set (map (HeapCell \<circ> owner_id) (owners v) @ borrow_roots v)"

inductive p4_reachable :: "memory \<Rightarrow> rval \<Rightarrow> address \<Rightarrow> bool" where
  root: "a \<in> p4_edges v \<Longrightarrow> p4_reachable s v a"
| child: "p4_reachable s v a \<Longrightarrow> observes s (Place a []) = ResVal w \<Longrightarrow>
    b \<in> p4_edges w \<Longrightarrow> p4_reachable s v b"

inductive p4_moved :: "memory \<Rightarrow> rval \<Rightarrow> heap_id \<Rightarrow> bool" where
  root: "UniqueHeap h \<in> set (owners v) \<Longrightarrow> p4_moved s v h"
| child: "p4_moved s v h \<Longrightarrow> at_nat (heap_cells s) h = Some (BoxValue w) \<Longrightarrow>
    UniqueHeap j \<in> set (owners w) \<Longrightarrow> p4_moved s v j"

text \<open>A value passed by reference may be aliased by another reader
  but it cannot depend on a uniquely owned allocation passed by value.\<close>
definition p4_separated where
  "p4_separated vs s \<longleftrightarrow> (\<forall>v \<in> set vs. \<forall>w \<in> set vs.
     \<forall>h. p4_moved s v h \<longrightarrow> (\<forall>m p. w = VRef m p \<longrightarrow>
        \<not> p4_reachable s w (HeapCell h)))"

definition p4_memory_ok where
  "p4_memory_ok vs s \<longleftrightarrow> (let edges = concat (map owners vs) @
      concat (map p4_stack_owners (stack_slots s)) @ concat (map p4_heap_owners (heap_cells s)) in
    (\<forall>h. UniqueHeap h \<in> set edges \<longrightarrow>
      count_list edges (UniqueHeap h) = 1 \<and>
      (at_nat (heap_cells s) h = Some BoxMoved \<or> (\<exists>v. at_nat (heap_cells s) h = Some (BoxValue v)))) \<and>
    (\<forall>h. count_list edges (SharedHeap h) \<le> strong_count s h))"

text \<open>Accounting by releasing both sides includes aliased Rc handles.
  External strong owners must remain usable. New cells may survive only
  through the result. The receiver and all borrowed arguments are retained.\<close>
definition p4_clean where
  "p4_clean vs s v t \<longleftrightarrow> p4_memory_ok [v] t \<and>
    (\<exists>n. stack_slots t = stack_slots s @ replicate n StackDead) \<and>
    (\<exists>n. heap_cells (drop_value v t) = heap_cells (fold drop_value vs s) @ replicate n HeapDead)"

definition p4_scope :: "p4_args \<Rightarrow> call_scope" where
  "p4_scope ds vs s \<longleftrightarrow> p4_calls ds vs s \<and> p4_memory_ok vs s \<and> p4_separated vs s"

definition p4_extended :: "p4_args \<Rightarrow> ('a \<Rightarrow> p4_args) \<Rightarrow> shape \<Rightarrow> ('b \<Rightarrow> shape) \<Rightarrow> ('a,'b) fn_spec" where
  "p4_extended ds ins result out = return_spec (\<lambda>_. True) (p4_scope ds)
    (\<lambda>x vs s. p4_calls (ins x) vs s)
    (\<lambda>y v t. \<exists>H. out y t H v \<and> result t H v)
    (\<lambda>vs s v t. p4_clean vs s v t \<and>
        (\<forall>W. p4_arguments ds s vs W \<longrightarrow> agrees_on (shared W) s t))"

definition p4_refine :: "(nat \<Rightarrow> rval list \<Rightarrow> rval action) \<Rightarrow>
   ('a \<Rightarrow> 'b) \<Rightarrow> ('a,'b) fn_spec \<Rightarrow> bool" where
  "p4_refine call f S \<longleftrightarrow> (\<forall>x vs s. fn_pre S x vs s \<longrightarrow>
     reaches (\<lambda>k. call k vs) s (fn_post S x (f x) vs s))"

theorem p4_return_iff:
  "p4_refine call f (return_spec A C I Out E) \<longleftrightarrow>
   execution_refinement call A C f I Out E"
  by (simp add: p4_refine_def fn_pre_def fn_post_def return_spec_def
      execution_refinement_def reaches_def)

definition p4_apply where
  "p4_apply ge p v k = apply_value k (eval_fuel k) ge p v"

text \<open>The transitive heap reachable from the retained receiver may
  acquire new Rc aliases, but its payload must remain observable. The
  callback postcondition is about the very state in which it was invoked.\<close>
definition p4_retained where
  "p4_retained s v u \<longleftrightarrow> mem_extends s u \<and>
    (\<forall>a. p4_reachable s v a \<longrightarrow>
      observes u (Place a []) = observes s (Place a [])) \<and>
    (\<forall>h. p4_reachable s v (HeapCell h) \<longrightarrow>
      0 < strong_count s h \<longrightarrow> 0 < strong_count u h)"

definition p4_dyn :: "genv \<Rightarrow> ('a,'b) fn_spec \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> shape" where
  "p4_dyn ge S f s F v \<longleftrightarrow> F = {} \<and> (\<exists>h n receiver.
      v = VRc h \<and> at_nat (heap_cells s) h = Some (RcValue (Suc n) receiver) \<and>
      (\<forall>u x vs. p4_retained s v u \<longrightarrow> p4_memory_ok (v#vs) u \<longrightarrow> fn_pre S x vs u \<longrightarrow>
        reaches (\<lambda>k. p4_apply ge (heap_root h) receiver k vs) u
          (\<lambda>w t. fn_post S x (f x) vs u w t \<and> p4_memory_ok [v,w] t \<and> p4_retained u v t)))"

definition p4_method_call where
  "p4_method_call ge tr t n k = invoke_method k (eval_fuel k) ge tr t n []"

definition p4_entry_call where
  "p4_entry_call ge p ts k xs = eval_call_with_types k ge p ts xs"

definition p4_rep :: "genv \<Rightarrow> ty \<Rightarrow> ('a \<Rightarrow> shape) \<Rightarrow> bool" where
  "p4_rep ge t R \<longleftrightarrow>
    (\<exists>x s v. p4_memory_ok [v] s \<and> R x s {} v) \<and>
    (\<forall>x s F v. R x s F v \<longrightarrow> p4_runtime ge t s F v \<and>
       (\<forall>y. R y s F v \<longrightarrow> x = y) \<and>
       (\<forall>u. p4_retained s v u \<longrightarrow> p4_typed ge u t v \<longrightarrow> R x u F v))"

end
