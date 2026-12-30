theory Check_Bodies
  imports RustLight_TV_Numeric.TV_Numeric_Test RustLight_Semantics.RL_Validation
begin

text \<open>The Peano case uses the ordinary evaluator. Build disjoint owned
  chains and caller slots for shared arguments, then demand that borrowed
  cells and slots survive, decoding and finally dropping the result.\<close>

definition chain_input :: "path_id \<Rightarrow> sym_id \<Rightarrow> sym_id \<Rightarrow> nat \<Rightarrow> memory \<Rightarrow> rval \<times> memory" where
  "chain_input path zero succ n s =
    fold (\<lambda>_ (v,t). (VCtor path succ [VBox (length (heap_cells t))],
           t\<lparr>heap_cells := heap_cells t @ [BoxValue v]\<rparr>))
       [0..<n] (VCtor path zero [],s)"

fun read_chain :: "nat \<Rightarrow> path_id \<Rightarrow> sym_id \<Rightarrow> sym_id \<Rightarrow> memory \<Rightarrow> rval \<Rightarrow> nat option" where
  "read_chain fuel path zero succ s v = (case fuel of 0 \<Rightarrow> None | Suc k \<Rightarrow>
     (case v of VCtor p c [] \<Rightarrow> if (p,c) = (path,zero) then Some 0 else None
       | VCtor p c [VBox h] \<Rightarrow> if (p,c) \<noteq> (path,succ) then None
          else (case at_nat (heap_cells s) h of
            Some (BoxValue w) \<Rightarrow> map_option Suc (read_chain k path zero succ s w)
          | _ \<Rightarrow> None)
       | _ \<Rightarrow> None))"

definition call_peano :: "genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> int list \<Rightarrow> num_res" where
  "call_peano ge target ts xs =
    (let tab = symbols ge in case (symbol tab ''Arith'',symbol tab ''Nat'',symbol tab ''ZeroNat'',symbol tab ''Suc'') of
      (Some a,Some n,Some zero,Some succ) \<Rightarrow>
       (let path = [a,n];
            build = (\<lambda>(t,x) (args,s).
              let (v,u) = chain_input path zero succ (nat x) s in case t of
                TyRef _ Shared _ \<Rightarrow> (args @ [VRef Shared (Place (StackSlot (length (stack_slots u))) [])],
                                  u\<lparr>stack_slots := stack_slots u @ [StackValue v]\<rparr>)
              | _ \<Rightarrow> (args @ [v],u));
            (args,s) = fold build (zip ts xs) ([],empty_memory);
            (r,t) = run (eval_call 2048 ge target args) s;
            read = read_chain (Suc (length (heap_cells t))) path zero succ;
            borrowed = (\<lambda>slot. case slot of StackValue v \<Rightarrow> read s v \<noteq> None \<and> read s v = read t v | _ \<Rightarrow> False);
            keep = list_all ((=) StackDead) (drop (length (stack_slots s)) (stack_slots t)) \<and>
                   take (length (stack_slots s)) (stack_slots t) = stack_slots s \<and> list_all borrowed (stack_slots s)
         in if length xs \<noteq> length ts \<or> \<not> list_all (\<lambda>x. x \<ge> 0) xs \<or> \<not> keep then ResStuck
           else case r of ResVal v \<Rightarrow>
              (let u = cleanup_from 0 (drop_value v t)
               in if \<not> list_all ((=) StackDead) (stack_slots u) \<or> \<not> list_all ((=) HeapDead) (heap_cells u)
                  then ResStuck
                  else (case v of VBool b \<Rightarrow> ResVal (Truth b)
                    | _ \<Rightarrow> (case read t v of Some x \<Rightarrow> ResVal (Number NaturalK (int x)) | None \<Rightarrow> ResStuck)))
           | ResPanic \<Rightarrow> ResPanic | ResTimeout \<Rightarrow> ResTimeout | _ \<Rightarrow> ResStuck)
    | _ \<Rightarrow> ResStuck)"

definition encoded :: "num_res \<Rightarrow> integer \<times> integer" where
  "encoded r = (case r of ResVal (Number NaturalK x) \<Rightarrow> (1,integer_of_int x)
     | ResVal (Truth b) \<Rightarrow> (2,if b then 1 else 0) | ResPanic \<Rightarrow> (3,0) | ResTimeout \<Rightarrow> (4,0)
     | _ \<Rightarrow> (5,0))"

definition check_bodies :: "integer \<Rightarrow> (integer list list \<times> integer list) list \<Rightarrow>
    (integer list \<times> integer list) list \<Rightarrow> (integer \<times> integer) list option" where
  "check_bodies profile files rows = do {
    c \<leftarrow> parse_crate (map (map_prod (map import_octets) import_octets) files);
    let ge = build_genv c; let tab = symbols ge;
    m \<leftarrow> symbol tab ''ArithmeticPeano_Test'';
    let p = (if profile = 0 then Structural else if profile = 1 then Wrapped else Checked);
    if p = Structural \<and> \<not> check_definitions ge then None else
    ty_map_options (\<lambda>(name,inputs). do {
      f \<leftarrow> lookup_symbol tab (import_octets name);
      (_,_,decl) \<leftarrow> function_context ge [m,f];
      let actuals = map int_of_integer inputs;
      Some (encoded (if p \<noteq> Structural then run_numeric 128 64 ge p [m,f] actuals
        else case decl of FnDecl _ _ (FnSig _ [] args _ []) _ \<Rightarrow>
          call_peano ge [m,f] (map snd args) actuals | _ \<Rightarrow> ResStuck)) }) rows }"

ML \<open>
local
  val run = @{code check_bodies}
  val octets = Rustlight_Import.octets
  fun label (1,x) = "value " ^ Int.toString x
    | label (2,x) = "bool " ^ Int.toString x
    | label (3,_) = "panic" | label (4,_) = "timeout" | label _ = "unsupported"
  fun input line = case space_explode "\t" line of
    key :: name :: args => (key,(octets name, map (the o Int.fromString) args))
    | _ => error "Invalid invocation"
  val output = Path.explode (getenv "BODY_OUT")
  fun package line = case space_explode "\t" line of
    [stage,p,src,calls] =>
      let val rows = map input (File.read_lines (Path.explode calls))
          val files = Rustlight_Import.inputs (Path.explode src)
            |> map (fn (ps,f) => (map octets ps,octets (File.read f)))
          val _ = writeln ("Checking " ^ src ^ " stage " ^ stage ^ " adapter " ^ p)
          val obs = run (the (Int.fromString p)) files (map snd rows)
             |> the_default (replicate (length rows) (6,0))
          fun result ((key,_),r) = stage ^ "\t" ^ key ^ "\t" ^
            (if fst r = 6 then "import-failed" else label r) ^ "\n"
      in File.append output (String.concat (map result (rows ~~ obs))) end
    | _ => error "Invalid package"
in
  val _ = File.write output ""
  val _ = List.app package (File.read_lines (Path.explode (getenv "BODY_LIST")))
end
\<close>
end
