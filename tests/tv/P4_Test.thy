theory P4_Test
  imports "../../tools/tv/goals/P4_Goals"
begin

section \<open>The two generated contracts preserve their original obligations\<close>

lemma ground_contract_unchanged:
  "p4_spec ds ins result out = interface (p4_calls ds)
    (\<lambda>x vs s. \<exists>W. p4_arguments (ins x) s vs W \<and> resource_ok s W)
    (\<lambda>y _ _ v t. \<exists>H. out y t H v \<and> result t H v)
    (\<lambda>_ vs s v t. \<forall>W. p4_arguments ds s vs W \<and> resource_ok s W \<longrightarrow>
      (\<exists>H. result t H v \<and> p4_frame W s H t))"
  by (simp only: p4_spec_def return_spec_full)

lemma extended_contract_unchanged:
  "p4_extended ds ins result out = interface (p4_scope ds)
    (\<lambda>x vs s. p4_calls (ins x) vs s)
    (\<lambda>y _ _ v t. \<exists>H. out y t H v \<and> result t H v)
    (\<lambda>_ vs s v t. p4_clean vs s v t \<and>
        (\<forall>W. p4_arguments ds s vs W \<longrightarrow> agrees_on (shared W) s t))"
  by (simp only: p4_extended_def return_spec_full)

text \<open>For a related call, neither a correct value alone nor correct
  resource accounting alone can establish refinement.\<close>
lemma both_postconditions_required:
  assumes "A x" "C vs s" "I x vs s"
  shows "\<not> execution_refinement call A C f I Out (\<lambda>_ _ _ _. False)"
    and "\<not> execution_refinement call A C f I (\<lambda>_ _ _. False) E"
  using assms unfolding execution_refinement_def by blast+

text \<open>Reject out-of-range machine payloads without narrowing the HOL domain.\<close>
lemma machine_overflow:
  "\<not> p4_machine U128 s F (VInt U128 (high_int U128 + 1))"
  by (simp add: p4_machine_def p4_atom_def)

lemma full_domain:
  "fn_domain (p4_spec ds ins result out) (Suc (2^128) :: nat)"
  by (simp add: p4_spec_def return_spec_def)

lemma wrapped_nat:
  "\<not> p4_big True s {} (VBigInt (-1))"
  "p4_big False s {} (VBigInt (-1))"
  by (simp_all add: p4_big_def p4_atom_def)

lemma stack_leak:
  "\<not> p4_frame W empty_memory H (empty_memory\<lparr>stack_slots := [StackValue VUnit]\<rparr>)"
proof -
  have "[StackValue VUnit] \<noteq> replicate n StackDead" for n by (cases n) auto
  then show ?thesis by (simp add: p4_frame_def empty_memory_def)
qed

lemma heap_leak:
  "\<not> p4_frame W empty_memory {} (empty_memory\<lparr>heap_cells := [BoxValue VUnit]\<rparr>)"
  by (auto simp: p4_frame_def empty_memory_def)

lemma shared_loans:
  "compatible (shared_places {p}) (shared_places {p})"
  "\<not> compatible (own_places {p}) (shared_places {p})"
  by (simp_all add: compatible_def exclusive_def dependencies_def separated_def)

lemma no_shared_write:
  assumes "p4_frame W s H t" "p \<in> shared W"
  shows "observes t p = observes s p"
  using assms by (auto simp: p4_frame_def agrees_on_def)

lemma shared_argument:
  assumes "observes s p = ResVal (VBool True)"
  shows "p4_arg True p4_bool s (VRef Shared p) (shared_places {p})"
    "\<not> p4_arg True p4_bool s (VRef Mut p) W"
  using assms by (auto simp: p4_arg_def p4_bool_def p4_atom_def separated_def)

lemma nullary_scope:
  "p4_calls [] [] s" "\<not> p4_calls [] [v] s"
  by (simp_all add: p4_calls_def resource_ok_def exclusive_def dependencies_def separated_def)

section \<open>Quantification and the extended boundary\<close>

lemma extended_full_domain:
  "fn_domain (p4_extended ds ins result out) x"
  by (simp add: p4_extended_def return_spec_def)

lemma impossible_admission:
  "map_of (fn_table ge) p = None \<Longrightarrow> \<not> p4_admit ge p ts"
  by (simp add: p4_admit_def)

lemma no_empty_model: "\<not> p4_rep ge t (\<lambda>(_::'a) s F v. False)"
  by (simp add: p4_rep_def)

lemma unique_interpretation:
  "p4_rep ge t R \<Longrightarrow> R x s F v \<Longrightarrow> R y s F v \<Longrightarrow> x = y"
  unfolding p4_rep_def by blast

lemma no_double_box:
  "\<not> p4_memory_ok [VBox h, VBox h] s"
proof
  assume ok: "p4_memory_ok [VBox h, VBox h] s"
  from ok[unfolded p4_memory_ok_def Let_def, THEN conjunct1, THEN spec[where x=h]]
  show False by simp
qed

lemma count_aliases:
  "p4_memory_ok [VRc h, VRc h] s \<Longrightarrow> 2 \<le> strong_count s h"
  unfolding p4_memory_ok_def Let_def
  by (drule conjunct2, drule spec[where x=h], simp add: numeral_2_eq_2)


lemma no_loan_to_moved:
  "\<not> p4_separated [VBox h, VRef Shared (heap_root h)] s"
proof -
  have "p4_moved s (VBox h) h" by (rule p4_moved.root) simp
  moreover have "p4_reachable s (VRef Shared (heap_root h)) (HeapCell h)"
    by (rule p4_reachable.root) (simp add: p4_edges_def)
  ultimately show ?thesis by (auto simp: p4_separated_def)
qed

lemma retained_payload:
  "p4_retained s (VRc h) u \<Longrightarrow> observes u (heap_root h) = observes s (heap_root h)"
  using p4_reachable.root[where v="VRc h" and a="HeapCell h" and s=s]
  by (auto simp: p4_retained_def p4_edges_def)

lemma flagged_stack_leak:
  "\<not> p4_clean vs s v (s\<lparr>stack_slots := stack_slots s @ [StackValue w]\<rparr>)"
proof -
  have "[StackValue w] \<noteq> replicate n StackDead" for n by (cases n) auto
  then show ?thesis by (auto simp: p4_clean_def)
qed

ML \<open>
local
  val _ = if TV_Family.path "M::N::run" aconv @{term "[''M'',''N'',''run'']"}
      andalso TV_Goals.wrap @{term "g :: genv"} "M::N" @{term "D :: shape"} aconv
        @{term "p4_ctor g [''M'',''N''] ''N'' [D]"}
      andalso #3 (TV_Family.method @{term "g :: genv"} "M::Tr::run" @{term TyBool}) aconv
        @{term "p4_method_call g (p4_path g [''M'',''Tr'']) TyBool (p4_symbol g ''run'')"}
      andalso not (exists (can TV_Family.path) ["","M:N","M::","::M","M::::N"])
    then () else error "Qualified path was flattened or a broken name was accepted"
  val tau = @{term "tau :: ty"}
  val rep = @{term "rel :: nat => shape"}
  val model = @{term "model :: ty => (nat => shape) => bool"} $ tau $ rep
  val formulas = map (fn c => c $ rep)
    [@{term "r :: (nat => shape) => bool"}, @{term "t :: (nat => shape) => bool"},
     @{term "s :: (nat => shape) => bool"}]
  val a = @{term "admit :: ty => bool"} $ tau
  val p = @{term "ready :: ty => bool"} $ tau
  val sealed = TV_Family.seal [tau] [rep] (formulas @ [a,p,model])
  fun check tag expected =
    if the (AList.lookup (op =) sealed tag) aconv expected then ()
    else error ("Wrong quantifier order for " ^ tag)
in
  val _ =
    let
      val orig = @{term "\<lambda>x::nat. (\<lambda>y::nat. (x,y,x), \<lambda>z::nat. (x,z,x))"}
      val bytes = YXML.string_of_body (TV_Archive.encode orig)
      val decoded = TV_Archive.decode (YXML.parse_body bytes)
      val cyclic = XML.Encode.list Term_XML.Encode.term_raw [Bound 0 $ Bound 0]
      val _ = if can TV_Archive.decode cyclic then error "Cyclic term accepted" else ()
    in if orig aconv decoded then () else error "Bound variable changed" end
  val _ =
    let
      val thy = @{theory}
      val c = @{const_name id}
      val (f,_,laws,[original]) = TV_Family.bind thy c ["A"] (Sign.the_const_type thy c)
        [("A",[@{class equal}])] []
      val [model] = TV_Family.variables (fastype_of f)
      val gate = Logic.mk_of_class (original,@{class equal})
    in if not (Sign.of_sort thy (original,[@{class equal}])) andalso
          Sign.of_sort thy (model,[@{class equal}]) andalso
          Term.exists_subterm (fn t => t aconv gate) laws then ()
       else error "A target bound silently narrowed the source type family" end
  val _ = check "N" @{term "\<exists>x::ty. admit x"}
  val _ = check "D" @{term "\<forall>x::ty. admit x \<longrightarrow> ready x"}
  val _ = check "J" @{term "\<exists>y::nat => shape. model (tau::ty) y \<and> r y \<and> t y \<and> s y"}
  val _ = check "X" @{term "\<exists>x::ty. admit x \<and> ready x \<and>
        (\<exists>y::nat => shape. model x y \<and> r y \<and> t y \<and> s y)"}
end
\<close>

end
