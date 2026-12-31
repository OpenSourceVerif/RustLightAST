theory General_Calls
  imports Adapter_Inputs
begin

text \<open>Build the call frame from the checked Rust signature. Preserve caller
  slots and borrowed heap cells. Inspect the actual output before dropping
  the value and ending the caller scope, including the panic boundary.\<close>

definition peano_shape where
  "peano_shape ge t = (let tab = symbols ge in do {
     a \<leftarrow> symbol tab ''Arith''; n \<leftarrow> symbol tab ''Nat'';
     zero \<leftarrow> symbol tab ''ZeroNat''; succ \<leftarrow> symbol tab ''Suc'';
     let p = [a,n];
     if t = TyAdt (PathRef p (Some p)) [] then Some (p,zero,succ) else None })"

definition numeric_input :: "genv \<Rightarrow> ty \<Rightarrow> int \<Rightarrow> memory \<Rightarrow> (rval \<times> memory) option" where
  "numeric_input ge t x s = (case t of TyInt i \<Rightarrow>
      (case checked_int i x of ResVal v \<Rightarrow> Some (v,s) | _ \<Rightarrow> None)
    | _ \<Rightarrow> (case peano_shape ge t of
        Some (p,z,c) \<Rightarrow> if x < 0 then None else Some (chain_input p z c (nat x) s)
      | None \<Rightarrow> do { v \<leftarrow> number_payload ge t x; Some (v,s) }))"

definition numeric_frame where
  "numeric_frame ge ts xs = fold (\<lambda>(t,x) acc. do {
      (vs,s) \<leftarrow> acc;
      case t of TyRef _ Shared u \<Rightarrow> do {
        (v,w) \<leftarrow> numeric_input ge u x s;
        Some (vs @ [VRef Shared (Place (StackSlot (length (stack_slots w))) [])],
           w\<lparr>stack_slots := stack_slots w @ [StackValue v]\<rparr>) }
       | _ \<Rightarrow> do { (v,w) \<leftarrow> numeric_input ge t x s; Some (vs @ [v],w) } })
     (zip ts xs) (Some ([],empty_memory))"

definition numeric_output where
  "numeric_output ge t v s = (case (t,v) of (TyInt i,VInt j x) \<Rightarrow>
     (if i = j then Some x else None)
    | _ \<Rightarrow> (case peano_shape ge t of
       Some (p,z,c) \<Rightarrow> map_option int (read_chain (Suc (length (heap_cells s))) p z c s v)
     | None \<Rightarrow> number_value ge t v))"

definition observed_call :: "genv \<Rightarrow> path_id \<Rightarrow> integer list \<Rightarrow> (integer \<times> integer \<times> integer) option" where
  "observed_call ge p xs = do {
     (_,_,_,ps,ret,_) \<leftarrow> prepare_instance ge p [];
     if length xs \<noteq> length ps then None else do {
       (vs,s) \<leftarrow> numeric_frame ge (map snd ps) (map int_of_integer xs);
       let (r,t) = run (unwind_boundary (eval_call 2048 ge p vs)) s;
       let n = length (stack_slots s);
       let u = cleanup_from 0 (case r of ResVal v \<Rightarrow> drop_value v t | _ \<Rightarrow> t);
       let read = (\<lambda>a v. map_option integer_of_int (numeric_output ge a v t));
       let borrowed = filter (\<lambda>((_,a),_). case a of TyRef _ Shared _ \<Rightarrow> True | _ \<Rightarrow> False) (zip ps xs);
       if length borrowed \<noteq> n \<or> take n (stack_slots t) \<noteq> stack_slots s \<or>
          \<not> list_all ((=) StackDead) (drop n (stack_slots t)) \<or>
          \<not> list_all ((=) StackDead) (stack_slots u) \<or> \<not> list_all ((=) HeapDead) (heap_cells u) \<or>
          \<not> list_all (\<lambda>(((_,a),x),slot). case (a,slot) of
              (TyRef _ Shared b,StackValue v) \<Rightarrow> read b v = Some x | _ \<Rightarrow> False)
              (zip borrowed (stack_slots s))
       then Some (7,0,0)
       else case r of ResVal v \<Rightarrow> (case (ret,v) of
          (TyBool,VBool b) \<Rightarrow> Some (3,if b then 1 else 0,0)
        | (TyTuple [a,b],VTuple [x,y]) \<Rightarrow> do { i \<leftarrow> read a x; j \<leftarrow> read b y; Some (2,i,j) }
        | _ \<Rightarrow> do { i \<leftarrow> read ret v; Some (1,i,0) })
        | ResPanic \<Rightarrow> Some (0,0,0) | ResTimeout \<Rightarrow> Some (5,0,0) | _ \<Rightarrow> Some (4,0,0) } }"

definition general_batch where
  "general_batch files rows = do {
     c \<leftarrow> parse_crate (map (map_prod (map import_octets) import_octets) (library_files files));
     let ge = build_genv c;
     if \<not> check_definitions ge then None else
       Some (map (\<lambda>(m,n,xs). do {
           md \<leftarrow> lookup_symbol (symbols ge) (import_octets m);
           f \<leftarrow> lookup_symbol (symbols ge) (import_octets n);
           observed_call ge [md,f] xs }) rows) }"

ML \<open>
local
  val run = @{code general_batch}
  val octets = Rustlight_Import.octets
  fun dec i = if i < 0 then "-" ^ Int.toString (~i) else Int.toString i
  fun parse s = if String.isPrefix "-" s then ~(the (Int.fromString (String.extract (s,1,NONE)))) else the (Int.fromString s)
  fun show (SOME (1,(x,_))) = "value " ^ dec x
    | show (SOME (2,(x,y))) = "pair " ^ dec x ^ " " ^ dec y
    | show (SOME (3,(v,_))) = "bool " ^ dec v
    | show (SOME (0,_)) = "panic"
    | show (SOME (t,_)) = "error " ^ dec t
    | show NONE = "argument failure"
  fun job s = case space_explode "\t" s of
     k::m::n::xs => (k,(octets m,(octets n,map parse xs)))
    | _ => error "malformed"
  val base = Path.explode (getenv "GENERAL_DIR")
  val out = base + Path.basic "results.tsv"
  fun batch line = case space_explode "\t" line of [stage,path,probe,tsv] =>
    let val files = Rustlight_Import.inputs (Path.explode path)
          |> map (fn (ps,f) => (map octets ps,octets (File.read f)))
        val files = if probe = "-" then files else
              files @ [([octets "CallProbe"], octets (File.read (Path.explode probe)))]
        val rows = map job (File.read_lines (Path.explode tsv))
        val _ = writeln ("Checking " ^ path)
        val obs = run files (map snd rows)
        val xs = case obs of NONE => error "definitions failed" | SOME vals => vals
        fun row ((id,_),v) = stage ^ "\t" ^ id ^ "\t" ^ show v ^ "\n"
    in File.append out (String.concat (map row (rows ~~ xs))) end
   | _ => error "bad job"
in val _ = List.app batch (File.read_lines (base + Path.basic "jobs.tsv")) end
\<close>
end
