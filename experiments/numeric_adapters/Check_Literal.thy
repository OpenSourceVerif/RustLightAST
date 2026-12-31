theory Check_Literal
  imports RustLight_Semantics.RL_Validation
begin

fun literal_bits :: "nat \<Rightarrow> path_id \<Rightarrow> sym_id \<Rightarrow> memory \<Rightarrow> rval \<Rightarrow> integer list option" where
  "literal_bits 0 p z s v = None"
| "literal_bits (Suc k) p z s v = (case v of
    VCtor q n [] \<Rightarrow> if (q,n) = (p,z) then Some [] else None
  | VCtor q n [VBool a,VBool b,VBool c,VBool d,VBool e,VBool f,VBool g,VBox h] \<Rightarrow>
      (if p \<noteq> q \<or> n \<noteq> last p then None else do {
         cell \<leftarrow> at_nat (heap_cells s) h;
         let x = foldr (\<lambda>b r. 2*r + (if b then 1 else 0)) [a,b,c,d,e,f,g] 0;
         case cell of BoxValue w \<Rightarrow> map_option (Cons x) (literal_bits k p z s w) | _ \<Rightarrow> None })
  | _ \<Rightarrow> None)"

definition literal_check where
  "literal_check ge m f p zero bs array = do {
    let bytes = import_octets bs;
    let cells = map (\<lambda>x. VInt U8 (int_of_integer x)) bs;
    let s = (if array then empty_memory\<lparr>stack_slots := [StackValue (VTuple cells)]\<rparr> else empty_memory);
    let arg = (if array then VRef Shared (Place (StackSlot 0) []) else VStr bytes);
    let (r,t) = run (eval_call 1024 ge [m,f] [arg]) s;
    let n = length (stack_slots s);
    case r of ResVal v \<Rightarrow> do {
       let u = cleanup_from 0 (drop_value v t);
       if take n (stack_slots t) = stack_slots s \<and> list_all ((=) StackDead) (drop n (stack_slots t))
          \<and> list_all ((=) StackDead) (stack_slots u) \<and> list_all ((=) HeapDead) (heap_cells u)
       then literal_bits (Suc (length bs)) p zero t v else None }
    | _ \<Rightarrow> None }"

definition run_literals where
  "run_literals files rows = do {
    c \<leftarrow> parse_crate (map (map_prod (map import_octets) import_octets) (library_files files));
    let ge = build_genv c; let lookup = symbol (symbols ge);
    m \<leftarrow> lookup ''HolP1''; f \<leftarrow> lookup ''i2r_literal''; z \<leftarrow> lookup ''ZeroLiteral''; l \<leftarrow> lookup ''Literal'';
    if \<not> check_definitions ge then None else do {
      (_,_,_,args,ret,_) \<leftarrow> prepare_instance ge [m,f] [];
      if map snd args \<noteq> [TyRef None Shared (TySlice (TyInt U8))] \<or>
         ret \<noteq> TyAdt (PathRef [m,l] (Some [m,l])) [] then None
      else Some (map (\<lambda>bs. map (literal_check ge m f [m,l] z bs) [False,True]) rows) } }"

ML \<open>
val _ = let
  val run = @{code run_literals}
  val dir = Path.explode (getenv "LITERAL_DIR")
  val files = Rustlight_Import.inputs (dir + Path.basic "original")
    |> map (fn (ps,f) => (map Rustlight_Import.octets ps, Rustlight_Import.octets (File.read f)))
  val rows = File.read_lines (dir + Path.basic "input") |> map (map (the o Int.fromString) o String.tokens Char.isSpace)
  fun render [SOME a,SOME b] = if a = b then space_implode " " (map Int.toString a) ^ "\n" else error "argument representations disagree"
    | render _ = error "call or cleanup failed"
in File.write (dir + Path.basic "observed") (String.concat (map render (the (run files rows)))) end
\<close>
end
