theory RL_Store
  imports RL_Events
begin

text \<open>Moving out preserves storage. A dead index is never reused.
  RcValue n v stores the actual number of strong handles, including handles
  in transit. Only positive counts denote live allocations. Shared payloads
  cannot be moved out through an ordinary place.\<close>

datatype stack_slot =
    StackValue rval
  | StackMoved
  | StackDead

datatype heap_cell =
    BoxValue rval
  | BoxMoved
  | RcValue nat rval
  | HeapDead

type_synonym stack = "stack_slot list"
type_synonym heap = "heap_cell list"

record memory =
  stack_slots :: stack
  heap_cells :: heap

definition empty_memory :: memory where
  "empty_memory = \<lparr>stack_slots = [], heap_cells = []\<rparr>"

datatype 'a action = Action (execute: "memory \<Rightarrow> ('a outcome \<times> memory)")

definition emit :: "'a outcome \<Rightarrow> 'a action" where "emit r = Action (Pair r)"
definition pure_v :: "'a \<Rightarrow> 'a action" where "pure_v x = emit (ResVal x)"
fun require_v :: "'a option \<Rightarrow> 'a action" where
  "require_v None = emit ResStuck" | "require_v (Some v) = pure_v v"

definition bind_v :: "'a action \<Rightarrow> ('a \<Rightarrow> 'b action) \<Rightarrow> 'b action" where
  "bind_v a f = Action (\<lambda>s. case execute a s of (r,s') \<Rightarrow>
    (case r of ResVal x \<Rightarrow> execute (f x) s' | ResReturn v \<Rightarrow> (ResReturn v,s')
     | ResBreak \<Rightarrow> (ResBreak,s') | ResContinue \<Rightarrow> (ResContinue,s')
     | ResPanic \<Rightarrow> (ResPanic,s') | ResStuck \<Rightarrow> (ResStuck,s') | ResTimeout \<Rightarrow> (ResTimeout,s')))"

adhoc_overloading Monad_Syntax.bind == bind_v

fun list_v :: "('a \<Rightarrow> 'b action) \<Rightarrow> 'a list \<Rightarrow> 'b list action" where
  "list_v f [] = pure_v []"
| "list_v f (x # xs) = do { y \<leftarrow> f x; ys \<leftarrow> list_v f xs; pure_v (y # ys) }"

fun at_nat :: "'a list \<Rightarrow> nat \<Rightarrow> 'a option" where
  "at_nat xs n = (if n < length xs then Some (xs ! n) else None)"

fun slot_value :: "stack_slot \<Rightarrow> rval option" where
  "slot_value StackMoved = Some VHole"
| "slot_value (StackValue v) = Some v"
| "slot_value StackDead = None"
fun value_slot :: "rval \<Rightarrow> stack_slot" where "value_slot VHole = StackMoved" | "value_slot v = StackValue v"

fun heap_value :: "heap_cell \<Rightarrow> rval option" where
  "heap_value (BoxValue v) = Some v"
| "heap_value BoxMoved = Some VHole"
| "heap_value (RcValue n v) = (if n = 0 then None else Some v)"
| "heap_value HeapDead = None"

fun value_box :: "rval \<Rightarrow> heap_cell" where
  "value_box VHole = BoxMoved" | "value_box v = BoxValue v"

fun cell_count :: "heap_cell option \<Rightarrow> nat" where
  "cell_count (Some (RcValue n _)) = n"
| "cell_count _ = 0"

definition strong_count :: "memory \<Rightarrow> heap_id \<Rightarrow> nat" where
  "strong_count s h = cell_count (at_nat (heap_cells s) h)"

fun root_value :: "memory \<Rightarrow> address \<Rightarrow> rval option" where
  "root_value s (StackSlot n) = Option.bind (at_nat (stack_slots s) n) slot_value"
| "root_value s (HeapCell n) = Option.bind (at_nat (heap_cells s) n) heap_value"

text \<open>Allocation records an index, even after retirement. A live root can
  hold a hole. Write permission concerns storage, independently of the
  source-level borrow checker and of the current contents of a field.\<close>

fun allocated :: "memory \<Rightarrow> address \<Rightarrow> bool" where
  "allocated s (StackSlot i) = (i < length (stack_slots s))"
| "allocated s (HeapCell i) = (i < length (heap_cells s))"

definition live :: "memory \<Rightarrow> address \<Rightarrow> bool" where
  "live s a \<longleftrightarrow> root_value s a \<noteq> None"

declare live_def[simp]

fun writable_root :: "memory \<Rightarrow> address \<Rightarrow> bool" where
  "writable_root s (StackSlot i) = live s (StackSlot i)"
| "writable_root s (HeapCell i) = (live s (HeapCell i) \<and> strong_count s i = 0)"

fun replace_root :: "memory \<Rightarrow> address \<Rightarrow> rval \<Rightarrow> memory option" where
  "replace_root s (StackSlot n) v =
     (if writable_root s (StackSlot n)
      then Some (s\<lparr>stack_slots := (stack_slots s)[n := value_slot v]\<rparr>) else None)"
| "replace_root s (HeapCell n) v =
     (if writable_root s (HeapCell n)
      then Some (s\<lparr>heap_cells := (heap_cells s)[n := value_box v]\<rparr>) else None)"

definition retire_from :: "nat \<Rightarrow> memory \<Rightarrow> memory" where
  "retire_from n t = t\<lparr>stack_slots := take n (stack_slots t) @
     replicate (length (stack_slots t) - n) StackDead\<rparr>"

definition alloc_slot :: "stack_slot \<Rightarrow> place action" where
  "alloc_slot v = Action (\<lambda>s. (ResVal (Place (StackSlot (length (stack_slots s))) []),
      s\<lparr>stack_slots := stack_slots s @ [v]\<rparr>))"

definition alloc_heap :: "heap_cell \<Rightarrow> heap_id action" where
  "alloc_heap c = Action (\<lambda>s. (ResVal (length (heap_cells s)),s\<lparr>heap_cells := heap_cells s @ [c]\<rparr>))"

fun subplace :: "place \<Rightarrow> member \<Rightarrow> place" where
  "subplace (Place root ps) f = Place root (ps @ [f])"

fun field_value :: "rval \<Rightarrow> member \<Rightarrow> rval option" where
  "field_value (VTuple xs) (TupleIdx i) = at_index xs i"
| "field_value (VCtor p n xs) (TupleIdx i) = at_index xs i"
| "field_value (VClosure c fs) (NamedField n) = map_of fs n"
| "field_value (VStruct p fs) (NamedField n) = map_of fs n"
| "field_value _ _ = None"

fun replace_field :: "rval \<Rightarrow> member \<Rightarrow> rval \<Rightarrow> rval" where
  "replace_field (VTuple xs) (TupleIdx i) v = VTuple (xs[index_value i := v])"
| "replace_field (VCtor p n xs) (TupleIdx i) v = VCtor p n (xs[index_value i := v])"
| "replace_field (VClosure c fs) (NamedField n) v =
     VClosure c (map (\<lambda>(k,u). (k,if k = n then v else u)) fs)"
| "replace_field (VStruct p fs) (NamedField n) v =
     VStruct p (map (\<lambda>(k,u). (k,if k = n then v else u)) fs)"
| "replace_field x _ _ = x"

fun project_value :: "member list \<Rightarrow> rval \<Rightarrow> rval option" where
  "project_value [] v = Some v"
| "project_value (f # fs) v = Option.bind (field_value v f) (project_value fs)"

fun replace_at :: "member list \<Rightarrow> rval \<Rightarrow> rval \<Rightarrow> rval option" where
  "replace_at [] old v = Some v"
| "replace_at (f # fs) old v = do { child \<leftarrow> field_value old f; x \<leftarrow> replace_at fs child v; Some (replace_field old f x) }"

text \<open>Both predicates require a valid projection. A moved field may
  be filled again, while a read also requires the entire value to be intact.\<close>

fun readable :: "memory \<Rightarrow> place \<Rightarrow> bool" where
  "readable s (Place a ps) =
    (case Option.bind (root_value s a) (project_value ps) of None \<Rightarrow> False | Some v \<Rightarrow> intact v)"

fun writable :: "memory \<Rightarrow> place \<Rightarrow> bool" where
  "writable s (Place a ps) =
    (writable_root s a \<and> Option.bind (root_value s a) (project_value ps) \<noteq> None)"

fun peek_place :: "place \<Rightarrow> rval action" where
  "peek_place (Place a path) = Action (\<lambda>s. execute (require_v
      (Option.bind (root_value s a) (project_value path))) s)"

definition read_place :: "place \<Rightarrow> rval action" where
  "read_place p = do { v \<leftarrow> peek_place p; if intact v then pure_v v else emit ResStuck }"

fun write_place :: "place \<Rightarrow> rval \<Rightarrow> unit action" where
  "write_place (Place a path) v = Action (\<lambda>s. case Option.bind (root_value s a) (\<lambda>x. replace_at path x v)
     of None \<Rightarrow> (ResStuck,s) | Some x \<Rightarrow>
       (case replace_root s a x of None \<Rightarrow> (ResStuck,s) | Some t \<Rightarrow> (ResVal (),t)))"

definition move_place :: "place \<Rightarrow> rval action" where
  "move_place p = do { v \<leftarrow> read_place p; write_place p VHole; pure_v v }"

definition read_or_move :: "genv \<Rightarrow> ty \<Rightarrow> place \<Rightarrow> rval action" where
  "read_or_move ge t p = (if copy_ty ge t then read_place p else move_place p)"

fun pointer_place :: "rval \<Rightarrow> place option" where
  "pointer_place (VRef _ p) = Some p" | "pointer_place (VBox n) = Some (Place (HeapCell n) [])"
| "pointer_place (VRc n) = Some (Place (HeapCell n) [])" | "pointer_place _ = None"

definition retain_rc :: "heap_id \<Rightarrow> rval action" where
  "retain_rc h = Action (\<lambda>s. case at_nat (heap_cells s) h of
      Some (RcValue (Suc n) v) \<Rightarrow>
        (ResVal (VRc h),s\<lparr>heap_cells := (heap_cells s)[h := RcValue (Suc (Suc n)) v]\<rparr>)
    | _ \<Rightarrow> (ResStuck,s))"

fun clone_val :: "nat \<Rightarrow> rval \<Rightarrow> rval action" where
  "clone_val 0 v = emit ResTimeout"
| "clone_val (Suc k) v = (case v of VBox n \<Rightarrow> do { x \<leftarrow> read_place (Place (HeapCell n) []);
     y \<leftarrow> clone_val k x; i \<leftarrow> alloc_heap (BoxValue y); pure_v (VBox i) }
   | VTuple xs \<Rightarrow> do { ys \<leftarrow> list_v (clone_val k) xs; pure_v (VTuple ys) }
   | VCtor p n xs \<Rightarrow> do { ys \<leftarrow> list_v (clone_val k) xs; pure_v (VCtor p n ys) }
   | VClosure c fs \<Rightarrow> do { ys \<leftarrow> list_v (\<lambda>(n,x). do { y \<leftarrow> clone_val k x; pure_v (n,y) }) fs; pure_v (VClosure c ys) }
   | VStruct p fs \<Rightarrow> do { ys \<leftarrow> list_v (\<lambda>(n,x). do { y \<leftarrow> clone_val k x; pure_v (n,y) }) fs; pure_v (VStruct p ys) }
   | VRc h \<Rightarrow> retain_rc h
   | VHole \<Rightarrow> emit ResStuck | VRef Mut _ \<Rightarrow> emit ResStuck | _ \<Rightarrow> pure_v v)"

fun clone_receiver :: "nat \<Rightarrow> ty \<Rightarrow> ty \<Rightarrow> rval \<Rightarrow> rval action" where
  "clone_receiver 0 receiver result v = emit ResTimeout"
| "clone_receiver (Suc k) receiver result v = (if receiver = result then clone_val (Suc k) v
     else case (receiver,v) of (TyRef _ _ t,VRef _ p) \<Rightarrow> do { x \<leftarrow> read_place p; clone_receiver k t result x }
        | _ \<Rightarrow> emit ResStuck)"

section \<open>Monad laws for actions\<close>

text \<open>Equality of actions observes both the outcome and the final memory,
  including executions that leave a computation early.\<close>

lemma action_ext:
  assumes "\<And>s. execute a s = execute b s"
  shows "a = b"
  using assms by (cases a; cases b) (simp add: fun_eq_iff)

lemma bind_v_pure_left[simp]: "bind_v (pure_v x) f = f x"
  by (rule action_ext) (simp add: bind_v_def pure_v_def emit_def)

lemma bind_v_pure_right[simp]: "bind_v a pure_v = a"
  by (rule action_ext)
     (auto simp: bind_v_def pure_v_def emit_def split: prod.splits outcome.splits)

lemma bind_v_assoc:
  "bind_v (bind_v a f) g = bind_v a (\<lambda>x. bind_v (f x) g)"
  by (rule action_ext)
     (auto simp: bind_v_def split: prod.splits outcome.splits)

lemmas action_monad_laws = bind_v_pure_left bind_v_pure_right bind_v_assoc

end
