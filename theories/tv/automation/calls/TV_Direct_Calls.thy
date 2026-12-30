theory TV_Direct_Calls
imports TV_Recursive_Exit
begin

section \<open>Evaluate direct arguments of a checked item call\<close>

ML \<open>
structure TV_Direct_Calls =
struct
open TV_Forward
fun paths test data =
 let fun walk u =
       let val (f,args)=strip_comb u
           val here=if test (head f) args then [u] else []
       in here @ maps walk args end
 in distinct (op aconv) (walk data) end

(* Discovery reads only resolved paths and preparation data from the
   current item. Identify nullary calls syntactically. Their bodies are
   passed to the ordinary expression rules, never to the evaluator. *)
fun prepare binding prep ctxt =
 let
   val (call,data)=HOLogic.dest_eq (conclusion (Thm.prop_of prep))
   val ge=at 0 call
   fun direct f args = f="ECall" andalso length args=3 andalso head (at 0 (hd args))="EPath"
   fun resolved u = if head (at 1 (at 0 u))="Some" then SOME (at 0 (at 1 (at 0 u))) else NONE
   val calls=paths direct data
   val eval=Code_Evaluation.dynamic_value_strict ctxt
   val items=distinct (op aconv) (map (fn u=> @{term item_callee} $ ge $ at 0 u) calls)
   val valid=filter (fn p=>eval p aconv @{term True}) items
   fun check u =
    if null (HOLogic.dest_list (at 1 u)) andalso null (HOLogic.dest_list (at 2 u)) then
        resolved (at 0 (at 0 u))
    else NONE
   val candidates=distinct (op aconv) (map_filter check calls)
   fun both f p=Envir.beta_norm (f $ ge $ p)
   fun declaration p =
    case eval (both @{term "\<lambda>(g::genv) p. map_option snd (prepare_call g p [])"} p) of
      Const (@{const_name Some},_) $ dec =>
       let val t=HOLogic.mk_prod (ge,dec)
           val body=Const (@{const_name Some}, fastype_of t --> Type (@{type_name option},[fastype_of t])) $ t
           val eq=HOLogic.mk_eq (both @{term "\<lambda>(g::genv) p. prepare_call g p []"} p,body)
           val refs=map_filter resolved (paths (fn f=>fn _=>f="EPath") dec)
           fun lookup path =
            let val l=both @{term "\<lambda>(g::genv) p. map_of (ctor_table g) p"} path
                val r=eval l
            in if head r="Some" then
              [both @{term "\<lambda>(g::genv) p. function_context g p=None"} path,
               both @{term "\<lambda>(g::genv) p. map_of (const_table g) p=None"} path,
               both @{term "\<lambda>(g::genv) p. prepare_call g p []=None"} path, HOLogic.mk_eq(l,r)] else [] end
       in eq :: maps lookup refs end
     | _ => []
   val facts=distinct (op aconv) (valid @ maps declaration candidates)
   val _=if null facts then error "No direct callee found" else ()
   val goal=HOLogic.mk_Trueprop (foldr1 HOLogic.mk_conj facts)
   val proof=Goal.prove ctxt [] [] goal (fn {context,...} =>
       CONVERSION (Code_Runtime.dynamic_holds_conv context) 1 THEN
       resolve_tac context [@{thm TrueI}] 1)
 in snd (Local_Theory.note ((binding,[]),[proof]) ctxt) end
(* Walk the argument list in evaluation order. For a checked nullary
   constructor expression TV_Construct.step returns its concrete value,
   including any allocated boxes, to the pending continuation. *)
fun pass active th ctxt =
 let val links=TV_Match_Dispatch.pieces th
     val rule=resolve_tac ctxt
     val link=SOLVED' (rule links)
     val place=rule @{thms tv_place_rvalue} THEN' SOLVED' (simp_tac ctxt)
     val call=rule @{thms resource_call} THEN' link THEN' rule @{thms borrow_item_path} THEN' link
     val solve=SOLVED' (simp_tac (ctxt addsimps @{thms read_place_def nth_append parameter_memory_def
        bind_v_def emit_def pure_v_def Let_def shared_copy}) THEN_ALL_NEW rule @{thms refl})
     (* The specialized clone step needs one unambiguous Peano layout.
        Other arguments can still use the generic copy or call rules. *)
     val load=case TV_Heap_Exit.layouts ctxt of
       [_] => simp_tac (put_simpset HOL_basic_ss ctxt addsimps @{thms parameter_memory_def}) THEN'
         TV_Heap_Exit.action [] ctxt
     | _ => K no_tac
     val copy=rule @{thms tv_var_copy} THEN' solve THEN' solve THEN' solve
     val done=rule @{thms tv_list_nil} THEN'
       simp_tac (put_simpset HOL_basic_ss ctxt addsimps @{thms rval.case eval_call_def[symmetric]})
     val args=rule @{thms tv_list_cons} THEN' FIRST' [load,copy,call]
     val literal=if active then TV_Construct.step links ctxt else K no_tac
     val step=FIRST' [args,done,literal]
 in simp_tac (put_simpset HOL_basic_ss ctxt addsimps @{thms eval_block_def enter_block.simps stmt.case list.map concat.simps append.simps Let_def if_True simp_thms})
    THEN' place THEN' call THEN' (REPEAT_DETERM o step) end

fun tactic mode active data table ctxt =
 TV_Unified.prove mode false data ctxt THEN_ALL_NEW (TRY o pass active table ctxt)
end
\<close>
end
