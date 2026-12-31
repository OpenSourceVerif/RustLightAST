theory RL_Place
  imports RL_Ownership
begin

fun auto_field :: "nat \<Rightarrow> place \<Rightarrow> member \<Rightarrow> place action" where
  "auto_field 0 p fld = emit ResTimeout"
| "auto_field (Suc k) p fld = do { x \<leftarrow> peek_place p; case pointer_place x of
    None \<Rightarrow> (if field_value x fld = None then emit ResStuck else pure_v (subplace p fld))
    | Some q \<Rightarrow> auto_field k q fld }"

fun callable_place :: "nat \<Rightarrow> place \<Rightarrow> (place \<times> rval) action" where
  "callable_place fuel p = (case fuel of 0 \<Rightarrow> emit ResTimeout | Suc k \<Rightarrow> do {
     v \<leftarrow> read_place p;
     case pointer_place v of None \<Rightarrow> pure_v (p,v) | Some q \<Rightarrow> callable_place k q })"

definition checked_index_place :: "nat \<Rightarrow> place \<Rightarrow> rval \<Rightarrow> place action" where
  "checked_index_place k p i = (case i of VInt Usize j \<Rightarrow> do {
     (q,v) \<leftarrow> callable_place k p;
     case v of VTuple xs \<Rightarrow>
        (if 0 \<le> j \<and> nat j < length xs then do {
           n \<leftarrow> require_v (checked_index (nat j)); pure_v (subplace q (TupleIdx n)) }
         else emit ResPanic)
     | VStr bs \<Rightarrow> (if 0 \<le> j \<and> nat j < length bs then
         alloc_slot (StackValue (VInt U8 (int (unat (byte_word (bs ! nat j)))))) else emit ResPanic)
     | _ \<Rightarrow> emit ResStuck } | _ \<Rightarrow> emit ResStuck)"

definition eval_place_step :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> expr \<Rightarrow> place action" where
  "eval_place_step k prev ge fr e = (case e of Expr node ann \<Rightarrow> (case node of
     EVar (Local s uid) \<Rightarrow> require_v (map_of (variables fr) uid)
   | EField e fld \<Rightarrow> do { p \<leftarrow> eval_place_at prev ge fr e; auto_field k p fld }
   | EUnOp OpDeref e \<Rightarrow> do { p \<leftarrow> eval_place_at prev ge fr e; v \<leftarrow> read_place p; require_v (pointer_place v) }
   | EIndex a i \<Rightarrow> do {
       p \<leftarrow> eval_place_at prev ge fr a; j \<leftarrow> eval_expr_at prev ge fr i; checked_index_place k p j }
   | _ \<Rightarrow> do { v \<leftarrow> eval_expr_at prev ge fr (Expr node ann); alloc_slot (StackValue v) }))"

end
