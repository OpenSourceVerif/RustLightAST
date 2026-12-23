theory TV_Rel_VCG
imports TV_Rel_WP
begin

text \<open>Apply rvcg to a rel_hoare or rwp goal. Supply prepare_call and
  constructor facts, local frame facts, and proved operation or callee
  contracts. The method returns ordinary subgoals. The simplifier leaves
  continuations alone until the value and intermediate store are known.\<close>
lemma keep_continuation: "s = t \<Longrightarrow> reaches A s Q = reaches A t Q" by simp
lemma choose_cong: "a = b \<Longrightarrow> choose_wp a L R = choose_wp b L R" by simp
lemma lookup_heap: "at_nat (heap_cells s) i = Some a \<Longrightarrow> i < length (heap_cells s)"
 by (auto split: if_splits)
lemma lookup_nth: "at_nat (heap_cells s) i = Some a \<Longrightarrow> heap_cells s ! i = a"
 by (auto split: if_splits)
lemma builtin_not: "\<not>copy_ty g t \<Longrightarrow> \<not>builtin_copy g t" by (cases t) simp_all

ML \<open>
structure Rel_VCG =
struct
val trace = Attrib.setup_config_bool @{binding rvcg_trace} (K false)
val max_depth = Attrib.setup_config_int @{binding rvcg_depth} (K 120)
fun method supplied ctxt =
 let
  fun goal_head th =
    (case Term.head_of (HOLogic.dest_Trueprop (Thm.concl_of th)) of
        Const (name,_) => name | _ => "") handle TERM _ => ""
  val (local_rules,facts) = List.partition (fn f => member (op =)
    [@{const_name rel_hoare},@{const_name reaches}] (goal_head f)) supplied
  fun specialize th = map_filter (fn f => try (fn () => th OF [f]) ()) facts
  val extra = maps specialize @{thms builtin_not lookup_heap lookup_nth}
  val ss = ctxt delsimps @{thms builtin_copy.simps(8)}
     addsimps (@{thms positional_def checked_index_def integer_of_nat_eq_of_nat
       parameter_memory_def parameter_frame_def read_place_def bind_v_def emit_def pure_v_def
       nth_append Let_def commit_bindings_def read_or_move_def move_place_def
       alloc_slot_def at_index_def index_value_def list_update_append reaches_constant_iff
       bind_value_def end_let_def cleanup_scope_def let_temps_def empty_frame_def
       strong_count_def literal_val_def} @ extra @ facts)
     |> Simplifier.add_cong @{thm keep_continuation}
     |> Simplifier.add_cong @{thm choose_cong}
  val calc = ss addsimps @{thms bind_args_def scoped_def eval_stmt_step_def
        eval_step_def eval_place_step_def eval_expr_step_def eval_path_def}
  val block = put_simpset HOL_basic_ss ctxt addsimps @{thms
      eval_block_def enter_block.simps list.map concat.simps Let_def if_True simp_thms}
  fun rule th = resolve_tac ctxt [th]
  fun side i = FIRST' [resolve_tac ctxt facts, assume_tac ctxt, SOLVED' (asm_full_simp_tac ss)] i
  fun tagged label tac i st =
    tac i st |> Seq.map (fn next => (if Config.get ctxt trace then writeln ("VCG " ^ label) else (); next))
  fun node th n =
    tagged (fst (Thm.get_name_hint th)) (fn i => rule th i THEN EVERY (replicate n (side i)))
  fun head t = (case Term.head_of t of Const (name,_) => Long_Name.base_name name | _ => "")
  fun kind t = (case try HOLogic.dest_Trueprop (Logic.strip_assums_concl t) of
      NONE => "" | SOME c => (case Term.strip_comb c of
        (Const (@{const_name reaches},_),[a,_,_]) => head (Term.strip_abs_body a)
      | _ => head c))
  (* Each shift leaves a universally quantified tail of fuel. A failed
     simplification preserves the obligation for the user. *)
  fun atomic label fuel i =
    tagged label (fn j => EVERY (replicate fuel (rule @{thm reaches_shift} j))
      THEN rule @{thm all_exec} j THEN SOLVED' (asm_full_simp_tac calc) j) i
  val use_exec = tagged "contract" (resolve_tac ctxt (specialize @{thm reaches_from_exec}))
  val contract = tagged "rel_contract" (fn i =>
    (rule @{thm wp_spec} i THEN resolve_tac ctxt local_rules i THEN side i))
  val local_rule = tagged "primitive_spec" (resolve_tac ctxt local_rules)
  fun expr i = FIRST' [
      node @{thm tv_block} 0, node @{thm tv_match_arm} 1, node @{thm tv_box_new} 0,
      node @{thm tv_clone_var_exact} 2, node @{thm path_direct} 1,
      node @{thm ctor_path_call} 4, node @{thm tv_lit} 1, node @{thm tv_tuple} 0,
      node @{thm wp_or} 0, node @{thm wp_and} 0, node @{thm wp_if} 0,
      node @{thm tv_unop} 2, node @{thm tv_binop} 2, node @{thm tv_var_transfer} 1,
      fn j => rule @{thm expr_stepI} j THEN atomic "path" 0 j] i
  fun red i = CHANGED (simp_tac ss i)
  fun step entry = SUBGOAL (fn (goal,i) =>
    (case kind goal of
       "rel_hoare" => node @{thm rel_intro} 0
     | "rwp" => node @{thm wp_sound} 0
     | "eval_call" => if entry then FIRST' [node @{thm tv_prepared_one} 2,
             node @{thm wp_many} 1] else FIRST' [contract,use_exec,local_rule]
     | "eval_block" => tagged "enter_block" (CHANGED o simp_tac block)
     | "eval_block_at" => FIRST' [node @{thm tv_block_nil(1)} 0,
            node @{thm tv_block_nil(2)} 0, node @{thm tv_block_cons} 0]
     | "eval_expr" => expr
     | "eval_place" => FIRST' [node @{thm tv_place_var} 1, node @{thm tv_place_deref} 0,
             node @{thm tv_place_rvalue} 1]
     | "eval_stmt" => FIRST' [node @{thm tv_stmt_let_var} 1, node @{thm tv_stmt_expr} 0,
             fn j => rule @{thm stmt_stepI} j THEN atomic "let_pattern" 2 j]
     | "eval_arms" => node @{thm wp_arm} 0
     | "match_pattern_with" => atomic "pattern" 4
     | "list_v" => FIRST' [node @{thm tv_list_cons} 0, node @{thm tv_list_nil} 0]
     | "bind_v" => node @{thm reaches_bind} 0
     | "bind_args" => atomic "args" 1
     | "as_bool" => CHANGED o simp_tac (put_simpset HOL_basic_ss ctxt addsimps @{thms as_bool.simps})
     | "choose_wp" => node @{thm chooseI} 0
     | "clone_val" => FIRST' [contract,local_rule,use_exec, atomic "simple_clone" 3, red]
     | _ => red) i)
  (* Expand just the entry. A recursive call needs a contract or an
     induction hypothesis, so expansion cannot justify itself. *)
  fun walk entry depth = SUBGOAL (fn (goal,i) =>
    if depth >= Config.get ctxt max_depth then all_tac else
    let val next = entry andalso member (op =) ["rel_hoare","rwp"] (kind goal)
    in ((DETERM o step entry) THEN_ALL_NEW walk next (depth+1) ORELSE' K all_tac) i end)
 in SIMPLE_METHOD' (fn i => CHANGED (walk true 0 i)) end
end
\<close>
method_setup rvcg = \<open>Attrib.thms >> Rel_VCG.method\<close>
end
