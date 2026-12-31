theory TV_Heap_Exit
imports "RustLight_TV_Automation.TV_Reuse_Peano" "RustLight_TV_Automation.TV_Match_Dispatch"
begin

section \<open>Forward facts for an owned match result\<close>

text \<open>The clone continuation exposes a fresh footprint, the actual
  stack and an append equation. A move uses the ordinary variable rule.
  Neither operation assumes that the result survives the enclosing scopes.\<close>

context peano_layout
begin
lemma clone_continue:
  assumes input: "rep s F x n"
    and cont: "\<And>v t H cs. rep t H v n \<Longrightarrow> H \<subseteq> fresh_heap s \<Longrightarrow>
     stack_slots t = xs \<Longrightarrow> heap_cells t = heap_cells s @ cs \<Longrightarrow> length cs = n \<Longrightarrow> Q v t"
  shows "reaches (\<lambda>k. clone_val k x) (s\<lparr>stack_slots := xs\<rparr>) Q"
proof -
  obtain v t H cs where a: "exec (\<lambda>k. clone_val k x) (s\<lparr>stack_slots := xs\<rparr>) v t"
    and b: "rep t H v n" "H \<subseteq> fresh_heap s" "stack_slots t = xs"
      "heap_cells t = heap_cells s @ cs" "length cs = n"
    using clone_exact[OF rep_slots[OF input, of xs]] by (auto simp: fresh_heap_def)
  show ?thesis by (rule reaches_from_exec[OF a], rule cont[OF b])
qed
lemma rep_key:
  "rep s F x n \<Longrightarrow> rep s G x m \<longleftrightarrow> G = F \<and> m = n"
  using rep_exact by blast
lemma rep_bound:
  "rep s F x n \<Longrightarrow> heap_root j \<in> F \<Longrightarrow> j < length (heap_cells s)"
  using member_rank by (fastforce split: if_splits)
lemma rep_stack_iff:
  "rep (s\<lparr>stack_slots := xs\<rparr>) F x n \<longleftrightarrow> rep s F x n"
  by (intro iffI; erule rep_same_heap; simp)
lemma rep_append_cells:
  "rep s F x n \<Longrightarrow> heap_cells t = heap_cells s @ cs \<Longrightarrow> rep t F x n"
  apply (rule rep_frame, assumption)
  apply (frule (1) rep_bound)
  by (simp add: nth_append)
lemma rep_fresh_apart:
  "rep s F x n \<Longrightarrow> H \<subseteq> fresh_heap s \<Longrightarrow> F \<inter> H = {}"
  by (auto simp: fresh_heap_def subset_iff; fastforce dest: rep_bound)
lemma rep_keep_drop:
  assumes r: "rep s F x n" "rep s G y m" "F \<inter> G = {}"
  shows "rep (drop_value x s) G y m"
  by (rule rep_frame[OF r(2)], subst drop_exact[OF r(1)]) (use r(3) in auto)
end

text \<open>Within a tuple owners are released from left to right. The depth
  budget for a later field is unchanged by releasing earlier fields.\<close>

lemma drop_tuple_cons:
  "drop_value (VTuple (v # vs)) s = drop_value (VTuple vs) (drop_value v s)"
proof -
  have e: "length (heap_cells (release (Suc (length (heap_cells s))) v s)) = length (heap_cells s)"
    by (rule release_shape[THEN conjunct2])
  show ?thesis unfolding drop_value_def by (subst e, simp only: release.simps owners.simps list.map concat.simps fold_append comp_apply)
qed
lemma cells_prefix:
  "j < length xs \<Longrightarrow> at_nat (xs @ ys) j = at_nat xs j"
  by (simp add: nth_append)

lemma exit_disjoint_sym: "F \<inter> G = {} \<Longrightarrow> G \<inter> F = {}" by blast
lemma exit_bool_ex: "(\<exists>b::bool. P b) \<longleftrightarrow> P True \<or> P False" by (metis (full_types) bool.exhaust)
lemma exit_union: "(if A then d else if B then d else z) = (if A \<or> B then d else z)" by simp

lemma exit_bool_head:
  "(C::call_scope) (VBool b # xs) s \<Longrightarrow> (b=True \<Longrightarrow> Q) \<Longrightarrow> (b=False \<Longrightarrow> Q) \<Longrightarrow> Q"
  by (cases b; blast)

text \<open>Register one Peano layout and the definitions of the public
  output and effect. The caller supplies the prepared call, certified
  dispatch facts and source equations. The input shape, intact facts and
  eliminators use the ordinary entry and dispatch registrations.
  Unsupported effects remain as proof obligations. This method handles
  normal expression exits, without recursive calls or borrowed results.\<close>

named_theorems tv_exit_layout and tv_exit_defs
ML \<open>
structure TV_Heap_Exit =
struct
val carry = Attrib.setup_config_bool \<^binding>\<open>tv_exit_keep\<close> (K true)
fun layouts ctxt = Named_Theorems.get ctxt \<^named_theorems>\<open>tv_exit_layout\<close>

fun action links ctxt =
 let
   val layout = the_single (layouts ctxt)
   val calc = (ctxt delsimps @{thms builtin_copy.simps}) addsimps
     (maps TV_Match_Dispatch.pieces links @
      Named_Theorems.get ctxt \<^named_theorems>\<open>tv_entry_intact\<close> @
      @{thms parameter_memory_def bind_v_def pure_v_def emit_def read_place_def move_place_def nth_append list_update_append})
   val solve = SOLVED' (asm_full_simp_tac calc THEN_ALL_NEW resolve_tac ctxt @{thms refl})
   val clone = resolve_tac ctxt @{thms tv_clone_var_exact[unfolded SYM_CLONE_def zero_ast_index_def]}
      THEN' solve THEN' solve THEN' resolve_tac ctxt [@{thm peano_layout.clone_continue} OF [layout]]
      THEN' assume_tac ctxt
   val move = resolve_tac ctxt @{thms tv_var_move} THEN' solve THEN' solve THEN' solve
 in clone ORELSE' move end

(* Normalize cleanup on the computed stack suffix. Keep at_nat intact so
   a drop can rewrite exactly the cells covered by its representation. *)
fun finish ctxt =
 let
   val layout = the_single (layouts ctxt)
   val defs = Named_Theorems.get ctxt \<^named_theorems>\<open>tv_exit_defs\<close>
   val base = (ctxt delsimps @{thms at_nat.simps} |> Splitter.del_split @{thm if_split})
   val calc = base addsimps (defs @ [@{thm peano_layout.rep_stack_iff} OF [layout]] @
     @{thms drop_tuple_cons cleanup_from_def retire_from_def parameter_memory_def numeral_eq_Suc})
   fun post {context, prems, concl,...} =
    let
      fun join rule xs ys = maps (fn x => map_filter (fn y => try (fn () => rule OF [x,y]) ()) ys) xs
      fun derive rule xs = map_filter (fn x => try (fn () => rule OF [x]) ()) xs
      fun localize rule = rule OF [layout]
      val key = localize @{thm peano_layout.rep_key}
      val initial = filter (fn th => can (fn r => key OF [r]) th) prems
      val more = join (localize @{thm peano_layout.rep_append_cells}) initial prems
      val fresh = join (localize @{thm peano_layout.rep_fresh_apart}) initial prems
      val apart = prems @ fresh @ derive @{thm exit_disjoint_sym} (prems @ fresh)
      val keep = localize @{thm peano_layout.rep_keep_drop}
      val exact = localize @{thm peano_layout.drop_exact}
      fun is_drop (Const (@{const_name drop_value},_) $ _ $ _) = true | is_drop _ = false
      fun collect (t as a $ b) = collect a #> collect b #> (if is_drop t then insert (op aconv) t else I)
        | collect (Abs (_,_,b)) = collect b | collect _ = I
      val drops = collect (Thm.term_of concl) [] |> sort (int_ord o apply2 Term.size_of_term)
      (* A nested drop is smaller than its consumer. Accumulate facts indexed
         by the actual memory term, including the memory before each drop. *)
      fun advance (_ $ x $ s) (rs,eqs) =
            let
              fun matches r =
                (case rev (snd (strip_comb (HOLogic.dest_Trueprop (Thm.prop_of r)))) of
                  _::v::_::u::_ => v aconv x andalso u aconv s | _ => false)
              val from = filter matches rs
              val kept = if Config.get context carry then maps (fn r => join (keep OF [r]) rs apart) from else []
              val _ = writeln ("TV_DROP " ^ Syntax.string_of_term context x ^ " kept=" ^ string_of_int (length kept))
            in (kept @ rs,derive exact from @ eqs) end
        | advance _ acc = acc
      val (rs,eqs) = fold advance drops (initial @ more,[])
      val simps = derive key rs @ eqs @ @{thms cells_prefix exit_bool_ex exit_union}
      val ss = (Simplifier.add_cong @{thm if_cong} context delsimps @{thms at_nat.simps} |> Splitter.del_split @{thm if_split}) addsimps
        (simps @ filter_out (fn r => member Thm.eq_thm initial r) prems)
    in simp_tac ss 1 end
 in asm_full_simp_tac calc THEN_ALL_NEW Subgoal.FOCUS post ctxt end

fun prove (prep,links,defs) ctxt =
  if length (layouts ctxt) <> 1 then K no_tac else
  TV_Resource_Entry.start (prep,[]) ctxt THEN'
  (TV_Match_Dispatch.cases links ctxt THEN_ALL_NEW
    (TV_Match_Dispatch.rewrite defs ctxt THEN'
     action links ctxt THEN' finish ctxt))
end
\<close>

method_setup tv_heap_exit = \<open>Attrib.thm -- Attrib.thms --| Scan.lift (Args.$$$ ":") -- Attrib.thms >>
  (fn ((prep,links),defs) => fn ctxt => SIMPLE_METHOD' (TV_Heap_Exit.prove (prep,links,defs) ctxt))\<close>
end
