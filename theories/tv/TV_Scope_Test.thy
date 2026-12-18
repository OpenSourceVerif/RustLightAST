theory TV_Scope_Test
  imports TV_Lifetime_Test
begin

section \<open>Observe a statement boundary before function return\<close>

definition scope_demo where
  "scope_demo = ''use std::rc::Rc;
fn demo() {
    let p = (Box::new(10u8), 20u8);
    let a = p.0;
    let b = a.clone();
    let r = &p.1;
    let c1 = Rc::new(99u8);
    let c2 = c1.clone();
    let c3 = c1;
}''"

definition stmt_prefix where
  "stmt_prefix src k = (do {
    c \<leftarrow> parse_crate [([],source_bytes src)];
    let ge = build_genv c;
    r \<leftarrow> resolve_crate ge c;
    t \<leftarrow> elaborate_crate ge r;
    let g = linked_genv t;
    n \<leftarrow> lookup_symbol (symbols g) (source_bytes ''demo'');
    ctx \<leftarrow> linked_context g [n];
    case ctx of (env,m,FnDecl _ _ _ (Body ss tail)) \<Rightarrow>
      Some (execute (foldl (\<lambda>acc st. do { fr \<leftarrow> acc; eval_stmt 64 env fr st })
         (pure_v empty_frame) (take k ss)) empty_memory) })"

lemma field_borrow_boundary:
  "(case stmt_prefix scope_demo 4 of Some (ResVal fr,s) \<Rightarrow>
     stack_slots s = [StackDead, StackValue (VTuple [VHole,VInt U8 20]), StackValue (VBox 0), StackDead, StackValue (VBox 1),
       StackDead, StackValue (VRef Shared (Place (StackSlot 1) [TupleIdx 1]))] \<and>
     heap_cells s = [BoxValue (VInt U8 10), BoxValue (VInt U8 10)]
     | _ \<Rightarrow> False)" by eval

lemma rc_move_boundary:
  "(case stmt_prefix scope_demo 7 of Some (ResVal fr,s) \<Rightarrow>
      drop 7 (stack_slots s) = [StackDead,StackMoved,StackDead,StackValue (VRc 2),StackValue (VRc 2)] \<and>
      strong_count s 2 = 2 \<and> at_nat (heap_cells s) 2 = Some (RcValue 2 (VInt U8 99))
    | _ \<Rightarrow> False)" by eval

lemma demo_return:
  "lifetime_run scope_demo ''demo'' [] empty_memory =
    Some (ResVal VUnit,empty_memory\<lparr>stack_slots := replicate 12 StackDead, heap_cells := replicate 3 HeapDead\<rparr>)"
  by eval

lemma nested_block_boundary:
  "(case stmt_prefix ''fn demo() { let x = Box::new(1u32); { let y = Box::new(2u32); } let z = 3u32; }'' 2
    of Some (ResVal fr,s) \<Rightarrow> stack_slots s = [StackDead,StackValue (VBox 0),StackDead,StackDead] \<and>
       heap_cells s = [BoxValue (VInt U32 1),HeapDead] | _ \<Rightarrow> False)" by eval

lemma extended_borrow_boundary:
  "(case stmt_prefix ''fn make() -> u32 { 7 } fn demo() { let r = &make(); let y = *r; }'' 1
    of Some (ResVal fr,s) \<Rightarrow>
       stack_slots s = [StackValue (VInt U32 7),StackDead,StackValue (VRef Shared (Place (StackSlot 0) []))]
    | _ \<Rightarrow> False)" by eval

lemma mixed_temp_boundary:
  "(case stmt_prefix ''fn make() -> u32 { 7 } fn demo() { let v = (&make(), *Box::new(2u32)); }'' 1
    of Some (ResVal fr,s) \<Rightarrow> stack_slots s =
      [StackValue (VInt U32 7), StackDead, StackDead,
       StackValue (VTuple [VRef Shared (Place (StackSlot 0) []), VInt U32 2])] \<and> heap_cells s = [HeapDead]
    | _ \<Rightarrow> False)" by eval

section \<open>Returned, discarded and overwritten owners\<close>

lemma extended_borrow_result:
  "lifetime_run ''fn make() -> u32 { 7 } fn test() -> u32 { let r = &make(); *r }'' ''test'' [] empty_memory =
   Some (ResVal (VInt U32 7),empty_memory\<lparr>stack_slots := replicate 3 StackDead\<rparr>)" by eval

lemma overwrite_owns:
  "lifetime_run ''fn test() -> Box<u32> { let mut x = Box::new(4u32); x = Box::new(6u32); x }''
    ''test'' [] empty_memory = Some (ResVal (VBox 1),empty_memory\<lparr>stack_slots := [StackDead,StackDead],
       heap_cells := [HeapDead, BoxValue (VInt U32 6)]\<rparr>)" by eval

lemma partial_transfer:
  "lifetime_run ''fn test() -> Box<u32> { let x = (Box::new(1u32),Box::new(2u32)); x.0 }''
    ''test'' [] empty_memory = Some (ResVal (VBox 0),empty_memory\<lparr>stack_slots := [StackDead,StackDead],
       heap_cells := [BoxValue (VInt U32 1), HeapDead]\<rparr>)" by eval

lemma rc_in_flight:
  "lifetime_run ''use std::rc::Rc; fn test() -> Rc<u32> { let x = Rc::new(4u32); x.clone() }''
    ''test'' [] empty_memory = Some (ResVal (VRc 0),empty_memory\<lparr>stack_slots := [StackDead,StackDead],
       heap_cells := [RcValue 1 (VInt U32 4)]\<rparr>)" by eval

lemma discarded_box:
  "lifetime_run ''fn test() { Box::new(42u32); }'' ''test'' [] empty_memory =
   Some (ResVal VUnit,empty_memory\<lparr>heap_cells := [HeapDead]\<rparr>)" by eval

lemma nested_early_return:
  "lifetime_run ''fn test() -> u32 { let x = Box::new(4u32); { let y = Box::new(7u32); return *y; } }''
    ''test'' [] empty_memory = Some (ResVal (VInt U32 7),empty_memory\<lparr>stack_slots := replicate 4 StackDead,
       heap_cells := [HeapDead,HeapDead]\<rparr>)" by eval

lemma deep_release:
  "let s = empty_memory\<lparr>heap_cells := [BoxValue (VInt U32 3),RcValue 2 (VBox 0),BoxValue (VRc 1),
      BoxValue (VInt U32 9)]\<rparr>;
    t = drop_value (VTuple [VBox 2, VHole, VRef Shared (Place (HeapCell 3) [])]) s
   in heap_cells t = [BoxValue (VInt U32 3),RcValue 1 (VBox 0),HeapDead,BoxValue (VInt U32 9)] \<and>
      strong_count t 1 = 1 \<and>
      heap_cells (drop_value (VRc 1) t) = [HeapDead,HeapDead,HeapDead,BoxValue (VInt U32 9)]" by eval

end
