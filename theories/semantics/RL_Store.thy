theory RL_Store
  imports RL_Events
begin

datatype slot_state = Alive rval | Moved
type_synonym store = "slot_state list"
type_synonym heap = "slot_state list"
record memory =
  stack_slots :: store
  heap_cells :: heap

definition empty_memory :: memory where "empty_memory = \<lparr>stack_slots = [], heap_cells = []\<rparr>"

datatype 'a action = Action (run_action: "memory \<Rightarrow> ('a outcome \<times> memory)")

definition emit :: "'a outcome \<Rightarrow> 'a action" where "emit r = Action (Pair r)"
definition pure_v :: "'a \<Rightarrow> 'a action" where "pure_v x = emit (ResVal x)"
fun require_v :: "'a option \<Rightarrow> 'a action" where
  "require_v None = emit ResStuck" | "require_v (Some v) = pure_v v"

definition bind_v :: "'a action \<Rightarrow> ('a \<Rightarrow> 'b action) \<Rightarrow> 'b action" where
  "bind_v a f = Action (\<lambda>s. case run_action a s of (r,s') \<Rightarrow>
    (case r of ResVal x \<Rightarrow> run_action (f x) s' | ResReturn v \<Rightarrow> (ResReturn v,s')
     | ResPanic \<Rightarrow> (ResPanic,s') | ResStuck \<Rightarrow> (ResStuck,s') | ResTimeout \<Rightarrow> (ResTimeout,s')))"

adhoc_overloading Monad_Syntax.bind == bind_v

fun list_v :: "('a \<Rightarrow> 'b action) \<Rightarrow> 'a list \<Rightarrow> 'b list action" where
  "list_v f [] = pure_v []"
| "list_v f (x # xs) = do { y \<leftarrow> f x; ys \<leftarrow> list_v f xs; pure_v (y # ys) }"

fun at_nat :: "'a list \<Rightarrow> nat \<Rightarrow> 'a option" where
  "at_nat xs n = (if n < length xs then Some (xs ! n) else None)"

fun slot_value :: "slot_state \<Rightarrow> rval" where "slot_value Moved = VHole" | "slot_value (Alive v) = v"
fun value_slot :: "rval \<Rightarrow> slot_state" where "value_slot VHole = Moved" | "value_slot v = Alive v"

fun root_value :: "memory \<Rightarrow> address \<Rightarrow> rval option" where
  "root_value s (StackSlot n) = map_option slot_value (at_nat (stack_slots s) n)"
| "root_value s (HeapCell n) = map_option slot_value (at_nat (heap_cells s) n)"

fun replace_root :: "memory \<Rightarrow> address \<Rightarrow> rval \<Rightarrow> memory" where
  "replace_root s (StackSlot n) v = s\<lparr>stack_slots := (stack_slots s)[n := value_slot v]\<rparr>"
| "replace_root s (HeapCell n) v = s\<lparr>heap_cells := (heap_cells s)[n := value_slot v]\<rparr>"

definition alloc_slot :: "slot_state \<Rightarrow> place action" where
  "alloc_slot v = Action (\<lambda>s. (ResVal (Place (StackSlot (length (stack_slots s))) []),
      s\<lparr>stack_slots := stack_slots s @ [v]\<rparr>))"

definition alloc_heap :: "rval \<Rightarrow> heap_id action" where
  "alloc_heap v = Action (\<lambda>s. (ResVal (length (heap_cells s)),s\<lparr>heap_cells := heap_cells s @ [Alive v]\<rparr>))"

fun subplace :: "place \<Rightarrow> member \<Rightarrow> place" where
  "subplace (Place root ps) f = Place root (ps @ [f])"

fun field_value :: "rval \<Rightarrow> member \<Rightarrow> rval option" where
  "field_value (VTuple xs) (TupleIdx i) = at_index xs i"
| "field_value (VCtor p n xs) (TupleIdx i) = at_index xs i"
| "field_value (VStruct p fs) (NamedField n) = map_of fs n"
| "field_value _ _ = None"

fun replace_field :: "rval \<Rightarrow> member \<Rightarrow> rval \<Rightarrow> rval" where
  "replace_field (VTuple xs) (TupleIdx i) v = VTuple (xs[index_value i := v])"
| "replace_field (VCtor p n xs) (TupleIdx i) v = VCtor p n (xs[index_value i := v])"
| "replace_field (VStruct p fs) (NamedField n) v =
     VStruct p (map (\<lambda>(k,u). (k,if k = n then v else u)) fs)"
| "replace_field x _ _ = x"

fun project_value :: "member list \<Rightarrow> rval \<Rightarrow> rval option" where
  "project_value [] v = Some v"
| "project_value (f # fs) v = Option.bind (field_value v f) (project_value fs)"

fun replace_at :: "member list \<Rightarrow> rval \<Rightarrow> rval \<Rightarrow> rval option" where
  "replace_at [] old v = Some v"
| "replace_at (f # fs) old v = do { child \<leftarrow> field_value old f; x \<leftarrow> replace_at fs child v; Some (replace_field old f x) }"

fun peek_place :: "place \<Rightarrow> rval action" where
  "peek_place (Place a path) = Action (\<lambda>s. run_action (require_v
      (Option.bind (root_value s a) (project_value path))) s)"

definition read_place :: "place \<Rightarrow> rval action" where
  "read_place p = do { v \<leftarrow> peek_place p; if intact v then pure_v v else emit ResStuck }"

fun write_place :: "place \<Rightarrow> rval \<Rightarrow> unit action" where
  "write_place (Place a path) v = Action (\<lambda>s. case Option.bind (root_value s a) (\<lambda>x. replace_at path x v)
     of None \<Rightarrow> (ResStuck,s) | Some x \<Rightarrow> (ResVal (), replace_root s a x))"

definition move_place :: "place \<Rightarrow> rval action" where
  "move_place p = do { v \<leftarrow> read_place p; write_place p VHole; pure_v v }"

definition read_or_move :: "genv \<Rightarrow> ty \<Rightarrow> place \<Rightarrow> rval action" where
  "read_or_move ge t p = (if copy_ty ge t then read_place p else move_place p)"

fun pointer_place :: "rval \<Rightarrow> place option" where
  "pointer_place (VRef _ p) = Some p" | "pointer_place (VBox n) = Some (Place (HeapCell n) [])"
| "pointer_place (VRc n) = Some (Place (HeapCell n) [])" | "pointer_place _ = None"

fun clone_val :: "nat \<Rightarrow> rval \<Rightarrow> rval action" where
  "clone_val 0 v = emit ResTimeout"
| "clone_val (Suc k) v = (case v of VBox n \<Rightarrow> do { x \<leftarrow> read_place (Place (HeapCell n) []);
     y \<leftarrow> clone_val k x; i \<leftarrow> alloc_heap y; pure_v (VBox i) }
   | VTuple xs \<Rightarrow> do { ys \<leftarrow> list_v (clone_val k) xs; pure_v (VTuple ys) }
   | VCtor p n xs \<Rightarrow> do { ys \<leftarrow> list_v (clone_val k) xs; pure_v (VCtor p n ys) }
   | VStruct p fs \<Rightarrow> do { ys \<leftarrow> list_v (\<lambda>(n,x). do { y \<leftarrow> clone_val k x; pure_v (n,y) }) fs; pure_v (VStruct p ys) }
   | VHole \<Rightarrow> emit ResStuck | VRef Mut _ \<Rightarrow> emit ResStuck | _ \<Rightarrow> pure_v v)"

fun clone_receiver :: "nat \<Rightarrow> ty \<Rightarrow> ty \<Rightarrow> rval \<Rightarrow> rval action" where
  "clone_receiver 0 receiver result v = emit ResTimeout"
| "clone_receiver (Suc k) receiver result v = (if receiver = result then clone_val (Suc k) v
     else case (receiver,v) of (TyRef _ _ t,VRef _ p) \<Rightarrow> do { x \<leftarrow> read_place p; clone_receiver k t result x }
        | _ \<Rightarrow> emit ResStuck)"

end
