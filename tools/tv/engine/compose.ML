(* The only contract table is scoped to one generated environment. The
   lookup key comes from the resolved ECall path, never a source name. *)
structure TV_Compose =
struct
open TV_Solver
type fact = {id:string,summary:thm,lookup:thm,cost:int,arity:int}
type origin = {path:term,eq:thm,lookup:thm,prep:thm}
fun facts cert [] = []
  | facts cert (row::rows) =
      let val h = @{thm tv_links_step(1)} OF [cert]
          val tail = @{thm tv_links_step(2)} OF [cert]
          val p = fst (HOLogic.dest_prod (snd (HOLogic.dest_prod row)))
          val item = {path=p,eq= @{thm tv_linkD(1)} OF [h],
              lookup= @{thm tv_linkD(2)} OF [h],prep= @{thm tv_linkD(3)} OF [h]}
      in item :: facts tail rows end

fun value r =
  case head r of
    "p4_exact" => at 0 r
  | "p4_tuple" => @{term VTuple} $ HOLogic.mk_list @{typ rval}
        (map value (HOLogic.dest_list (at 0 r)))
  | "p4_ctor" => @{term VCtor} $ (@{term p4_path} $ at 0 r $ at 1 r) $
       (@{term p4_symbol} $ at 0 r $ at 2 r) $
       HOLogic.mk_list @{typ rval} (map value (HOLogic.dest_list (at 3 r)))
  | _ => raise Outside (head r)

fun encodings f spec =
  let
    val (A,U) = Term.dest_funT (fastype_of f)
    val x = Free ("arg",A)
    val y = Free ("result",U)
    val ds = map HOLogic.dest_prod (HOLogic.dest_list (apply (at 1 spec) x))
    val _ = if forall (fn (b,_) => b aconv @{term False}) ds then () else raise Outside "loan"
    val vs = HOLogic.mk_list @{typ rval} (map (value o snd) ds)
  in (lambda x vs,lambda y (value (apply (at 3 spec) y)),length ds) end

fun call_path kind =
  let val ptr = at 0 (at 0 kind)
  in if head ptr = "EPath" then at 0 (at 1 (at 0 ptr)) else raise Outside "indirect" end

(* A syntactic self edge selects a well-founded proof rule only.
   Its induction hypothesis explicitly requires a decrease at every use. *)
fun measure ctxt (_,_,profile,f,_,quote) =
  if profile <> "ground" then NONE else
  let
    val (p,d) = HOLogic.dest_prod (snd (HOLogic.dest_prod (the quote)))
    fun self (t as (Const (@{const_name ECall},_) $ _ $ _ $ _)) =
          (call_path t aconv p handle Outside _ => false)
      | self _ = false
    val A = domain_type (fastype_of f)
  in if Sign.of_sort (Proof_Context.theory_of ctxt) (A,[@{class size}])
      andalso Term.exists_subterm self d
     then SOME (Const (@{const_name size},A --> @{typ nat})) else NONE end

fun key kind =
  if member (op =) ["EBinOp","EUnOp"] (head kind) then head (at 0 kind) else head kind

fun ready (_,_,profile,f,spec,quote) =
  if profile <> "ground" then NONE else
  let
    val row = the quote
    val (_,(_,d)) = HOLogic.dest_prod row ||> HOLogic.dest_prod
    val b = snd (HOLogic.dest_prod (snd (HOLogic.dest_prod (snd (HOLogic.dest_prod d)))))
    val _ = if null (HOLogic.dest_list (at 0 b)) andalso head (at 1 b)="Some"
      then () else raise Outside "block"
    val e = at 0 (at 1 b)
    fun allowed t = if head t <> "Expr" orelse length (fields t) <> 2 then false else
      not (member (op =) ["EPath","ELit","EVar","EMethod","ETuple","ECall","EIf","EBlock",
        "OpNot","OpAnd","OpOr","EBinOp"] (key (at 0 t)))
    val _ = if Term.exists_subterm allowed e then raise Outside "expression" else ()
    val types = encodings f spec
  in SOME (row,types,e) end handle Outside _ => NONE

fun lookup (table:fact Termtab.table) kind =
  case Termtab.lookup table (call_path kind) of SOME item => item | NONE => raise Outside "callee"

fun cost table e =
  let
    fun count (t as (f $ x)) n =
        if fastype_of t = @{typ ekind} andalso head t = "ECall"
        then count x (n + #cost (lookup table t))
        else count f (count x n)
      | count _ n = n
  in count e 0 end

fun step ctxt trace table source =
  let
    val simp = ctxt addsimps @{thms bind_args_def bind_value_def commit_bindings_def
      read_or_move_def move_place_def read_place_def alloc_slot_def bind_v_def pure_v_def
      literal_val_def emit_def nth_append list_update_append empty_frame_def tv_dead_zero
      reaches_constant_iff cleanup_from_def retire_from_def numeral_eq_Suc}
    fun one th = resolve ctxt th
    fun tick message st =
      (trace message st; Seq.single st)
    val finish = simp_tac simp 1 THEN REPEAT_DETERM (one @{thm conjI} ORELSE one @{thm refl})
    val side = SELECT_GOAL (finish THEN COND Thm.no_prems all_tac no_tac) 1
    fun descend src depth = SUBGOAL (fn (goal,_) =>
      if depth>128 then no_tac else
      let
        val c = conclusion goal
        val kind = at 0 (at 3 c)
        val k = key kind
        fun run th rest = one th THEN EVERY rest THEN tick (rule_name th ^ "/" ^ head src ^ "/" ^ k)
        fun child t = descend t (depth+1)
        fun sync name th children =
          run th (map (fn j => child (if head src = name andalso length (fields src) > j then at j src else src)) children)
        fun sequence [] = one @{thm forward_nil}
          | sequence (u::us) = one @{thm forward_cons} THEN child u THEN sequence us
        fun invoke () =
          let
            val {summary,lookup,id,arity,...} = lookup table kind
            val rule = @{thm forward_callee} OF [summary,lookup]
            val inputs = HOLogic.dest_list (at 2 kind)
            val x = if arity=0 then @{term "()"} else
               if length (fields src)=arity andalso null (Term.loose_bnos src)
               then HOLogic.mk_tuple (fields src) else raise Outside "arguments"
            val _ = if fastype_of x = domain_type (fastype_of (at 3 (bool (Thm.prop_of summary)))) then () else raise Outside "call_type"
            val specialized = Drule.infer_instantiate ctxt [(("x",0),Thm.cterm_of ctxt x)] rule
          in run specialized [sequence inputs,side,tick ("callee/" ^ id)] end
      in case k of
        "ELit" => run @{thm forward_literal} [side]
      | "EVar" => run @{thm forward_copy} [side,side,side] ORELSE
                    run @{thm forward_move} [side,side,side]
      | "EMethod" => run @{thm forward_clone_zero}
                      [side,side,one @{thm reaches_shift},side]
      | "ETuple" => run @{thm forward_tuple} [sequence (HOLogic.dest_list (at 0 kind))]
      | "OpNot" => sync "Not" @{thm forward_not} [0]
      | "OpAnd" => sync "conj" @{thm forward_and} [0,1]
      | "OpOr" => sync "disj" @{thm forward_or} [0,1]
      | "EBlock" => run @{thm forward_block} [child src,side]
      | "EIf" =>
          let fun part n = child (if head src="If" andalso length (fields src)=3 then at n src else src)
          in run @{thm forward_if} [part 0,side,part 1,part 2,side] end
      | "ECall" => invoke ()
      | _ => if head kind="EBinOp" then run @{thm forward_binary}
                 [side,side,child src,child src,side] else no_tac
      end) 1
  in (side,descend source 0) end

fun build ctxt ge table trace (origin:origin) (i,c,_,f,_,_) (encode,result,arity) e =
  let
    val depth = 2*arity + cost table e
    val types = map fastype_of [ge,#path origin,encode,f,result] @ [@{typ nat}]
    val pred = Const (@{const_name tv_summary},types ---> HOLogic.boolT)
    val goal = HOLogic.mk_Trueprop (list_comb (pred,[ge,#path origin,encode,f,result,HOLogic.mk_nat depth]))
    val defs = Proof_Context.get_thms ctxt (c ^ "_def") handle ERROR _ => []
    val _ = if null defs orelse Thm_Deps.has_skip_proof defs then raise Outside "equations" else ()
    val simple = basic ctxt (@{thms split_paired_all prod.case fst_conv snd_conv} @ defs)
    val clean = ctxt addsimps @{thms cleanup_from_def retire_from_def numeral_eq_Suc
      tv_dead_def}
    val src = Simplifier.rewrite simple (Thm.cterm_of ctxt f)
      |> Thm.rhs_of |> Thm.term_of |> Term.strip_abs_body
    val (side,walk) = step ctxt trace table src
    fun rule th = resolve ctxt th
    val start = Goal.init (Thm.cterm_of ctxt goal)
    val prefer = member (op =) [("OpNot","Not"),("OpAnd","conj"),("OpOr","disj"),
       ("EIf","If"),("ETuple","Pair")] (key (at 0 e),head src)
    fun attempt aligned =
      let
        val body = (if aligned then @{thm forward_aligned} else @{thm forward_body}) OF [#prep origin]
        val label = if aligned then "align" else "synthesize"
        val tactic = rule @{thm tv_summaryI} THEN simp_tac simple 1 THEN rule body THEN
          rule @{thm exec_shift} THEN rule @{thm execI_all} THEN side THEN
          (fn st => (trace label st; Seq.single st)) THEN walk THEN
          (if aligned then all_tac else SOLVED' (simp_tac ctxt) 1) THEN SOLVED' (simp_tac clean) 1
      in first tactic start end
  in case get_first attempt (if prefer then [true,false] else [false]) of
     SOME done =>
       let val th = Goal.finish ctxt done
           val _ = TV_Goals.check (Thm.prop_of th aconv goal) "Summary changed"
       in {id=i,summary=th,lookup= #lookup origin,cost=depth,arity=arity} end
   | NONE => raise Outside "body" end

fun close ctxt (origin:origin) (fact:fact) st =
  let
    val th = @{thm tv_summary_entry} OF [#summary fact]
    val rules = @{thms tv_spine.intros flat_basic flat_pair flat_wrapper
      points_exact points_pair points_wrapper} @ payload
    val tac = simp_tac (basic ctxt [#eq origin]) 1 THEN resolve ctxt th THEN
      REPEAT_DETERM (resolve_tac ctxt rules 1 ORELSE SOLVED' (simp_tac ctxt) 1)
  in case first (tac THEN COND Thm.no_prems all_tac no_tac) st of
       SOME done => done | NONE => raise Outside "interface" end
end
