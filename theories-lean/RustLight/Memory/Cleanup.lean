import RustLight.Memory.Access

/-!
# Clone, drop and the end of scopes

What can be done with the memory, second part: `theories/semantics/memory/RL_Cleanup.thy`.

Not in Isabelle: `Drop` implementations, `Weak`, numeric addresses, and that a panic ends the scopes it
leaves.
-/

namespace RustLight

/-! ## `Rc` and clone -/

/-- The numbers of the owners of a cell that belongs to `Rc`s. -/
def Mem.counts (m : Mem) (h : Nat) : Counts :=
  if m.live (.HeapCell h) then ((m.heap_blocks[h]?).bind (·.counts)).getD ⟨0, 0⟩ else ⟨0, 0⟩

/-- `RL_Store.strong_count`. -/
def Mem.strong_count (m : Mem) (h : Nat) : Nat := (m.counts h).strong

/-- `RL_Cleanup.dec_rc`, and the other changes of the numbers. -/
def set_counts (h : Nat) (f : Counts → Counts) : Act Unit :=
  modify_mem fun m => { m with heap_blocks := m.heap_blocks.modify h fun b => { b with counts := b.counts.map f } }

/-- One more `Weak`. -/
def retain_weak (h : Nat) : Act Unit := set_counts h fun c => { c with weak := c.weak + 1 }

/-- An `Rc` counts its owners in front of the value. Its pointer has to be one that may write
there: one that was made from a reference to the value may not. -/
def write_counters (p : Pointer) : Act Unit :=
  if p.tag = 0 then pure () else access .Write { root := p.root, path := [.NamedField COUNTERS], tag := p.tag }

/-- The memory after a shared reference to the target of `p` was made: all of it that is not in a cell
has been read. -/
def Mem.read_frozen (m : Mem) (p : Pointer) : Option Mem :=
  if !m.aliasing then some m
  else match m.borrows.lookup p.root with
    | none => some m
    | some bs =>
      let t := m.type_at p
      m.access_ways .Read p bs (((m.ways_to p (frozen_parts m.ge (type_fuel m.ge t) t)).filter (·.2)).map (·.1))

/-- What the functions of an `Rc` do before they use its counters: they make a shared reference to
the counters and the value. -/
def use_counters (p : Pointer) : Act Unit := do
  set_mem (← require_v ((← get_mem).read_frozen p) .Alias)
  write_counters p

/-- `RL_Store.retain_rc`: one more owner for the value at `p`. `weak`: made by a `Weak`, which has
references to the counters alone. -/
def retain_rc (p : Pointer) (weak : Bool := false) : Act Val := do
  let .HeapCell h := p.root | stuck .BadFree
  if !(← look (·.live p.root)) then stuck .Dangling
  else if (← look (·.strong_count h)) = 0 then stuck .Contract
  else do
    if weak then write_counters p else use_counters p
    set_counts h fun c => { c with strong := c.strong + 1 }
    return .VRc p

/-- `RL_Store.clone_val`: the derived `clone` of the value `v` at the place `p`.
`user` gives the written `Clone::clone` of a type, if it has one; Isabelle does
not have these. -/
def clone_at (user : AdtId → Option (Pointer → Act Val)) : Nat → Pointer → Val → Act Val
  | 0, _, _ => emit .ResTimeout
  | k + 1, p, v =>
    let parts := fun (p : Pointer) (vs : List Val) => vs.zipIdx.mapM fun (x, i) => clone_at user k (p.sub (.TupleIdx i)) x
    let fields := fun (fs : List (SymId × Val)) => fs.mapM fun (n, x) => return (n, ← clone_at user k (p.sub (.NamedField n)) x)
    match v with
    | .VBox q => do
      let x ← clone_at user k q (← read_place q)
      return .VBox { root := .HeapCell (← alloc_heap (← target_type q) (.Alive x)) }
    | .VRc q => retain_rc q
    | .VWeak h => do
      retain_weak h
      return v
    | .VVec _ n => do
      let q ← follow v
      let t ← target_type q
      let vec := fun (h : Nat) => Val.VVec { root := .HeapCell h, elems := some (0, n) } n
      if builtin_copy (← look (·.ge)) t then return vec (← copy_cell false t q)
      match ← read_place q with
      | .VTuple xs => do
        let start := (q.elems.map (·.1)).getD 0
        let ys ← xs.zipIdx.mapM fun (x, i) => clone_at user k ({ q with elems := none }.sub (.TupleIdx (start + i))) x
        return vec (← alloc_heap t (.Alive (.VTuple ys)))
      | _ => stuck
    | .VTuple vs => return .VTuple (← parts p vs)
    | .VCtor c n vs => match user c with
      | some run => run p
      | none => return .VCtor c n (← parts p vs)
    | .VStruct c n fs => match user c with
      | some run => run p
      | none => return .VStruct c n (← fields fs)
    | .VClosure c fs => return .VClosure c (← fields fs)
    | .VManual x => return .VManual (← clone_at user k (p.sub (.TupleIdx 0)) x)
    -- Only what is `Copy` can be cloned in a `MaybeUninit`; it may be a hole.
    | .VMaybe x => return .VMaybe (← if intact x then clone_at user k (p.sub (.TupleIdx 0)) x else pure x)
    | .VRefCell n x =>
      if n < 0 then emit (.ResPanic .AlreadyMutBorrowed)
      else return .VRefCell 0 (← clone_at user k (p.sub (.TupleIdx 1)) x)
    | .VHole | .VRef .Mut _ | .VGuard _ _ _ => stuck
    | _ => return v

/-! ## Drop

A value is dropped in its place, since a `Drop` implementation gets a reference
to it: first the implementation runs, then the parts are dropped in order. A hole
owns nothing, so what was moved out is not dropped. -/

/-- `user`: what `Drop::drop` does to the value of a type at a place, if the type
implements `Drop`. `fuel`: for a drop. `lend`: go on with a new reference to a place, which is
protected until then. -/
structure Dropper where
  fuel : Nat
  user : AdtId → Option (Pointer → Act Unit)
  lend : Pointer → (Pointer → Act Unit) → Act Unit := fun p a => a p

mutual

/-- Dropping the value does something. -/
def needs_drop (d : Dropper) : Val → Bool
  | .VBox _ | .VRc _ | .VWeak _ | .VVec _ _ | .VGuard _ _ _ => true
  | .VTuple vs => any_needs_drop d vs
  | .VUnion c _ => (d.user c).isSome
  | .VCtor c _ vs => (d.user c).isSome || any_needs_drop d vs
  | .VStruct c _ fs => (d.user c).isSome || any_field_needs_drop d fs
  | .VClosure _ fs => any_field_needs_drop d fs
  | .VRefCell _ v => needs_drop d v
  | _ => false

def any_needs_drop (d : Dropper) : List Val → Bool
  | [] => false
  | v :: vs => needs_drop d v || any_needs_drop d vs

def any_field_needs_drop (d : Dropper) : List (SymId × Val) → Bool
  | [] => false
  | (_, v) :: fs => needs_drop d v || any_field_needs_drop d fs

end

/-- A type that implements `Drop` is in the value, not counting what a pointer leads to. -/
def runs_user (d : Dropper) : Val → Bool := Val.any fun v => match v with
  | .VCtor c _ _ | .VStruct c _ _ | .VUnion c _ => if (d.user c).isSome then some true else none
  | .VManual _ | .VMaybe _ => some false
  | _ => none

/-- An implementation of `Drop` runs for a part of the value, while the value as a whole is lent to
the function that drops it. -/
def lent_whole (d : Dropper) (v : Val) : Bool :=
  (match v with
    | .VTuple vs | .VCtor _ _ vs => vs.any (runs_user d)
    | .VStruct _ _ fs | .VClosure _ fs => fs.any (runs_user d ·.2)
    | .VRefCell _ v => runs_user d v
    | _ => false) && intact v

/-- `RL_Cleanup.free_cell`: the storage ends. For the aliasing rules this is a
write by the owner, whose tag is `tag`; no call may be left that has a reference
to it as an argument. -/
def free_cell (h : Nat) (tag : Tag := 0) : Act Unit := do
  let a := Address.HeapCell h
  access .Write { root := a, tag }
  if ← look (fun m => (m.borrows.lookup a).any (!·.may_end m.active)) then stuck .Alias
  modify_mem fun m => ({ m with borrows := m.borrows.filter (·.1 != a) }.without_padding a).set_entry a .Dead

/-- Run an action for its effect; if it panics, `rest` runs all the same. -/
def then_always (a rest : Act Unit) : Act Unit := fun m =>
  match a m with
  | (.ResPanic r, m) => match rest m with
    | (.ResVal (), m) => (.ResPanic r, m)
    | other => other
  | (.ResVal (), m) => rest m
  | other => other

/-- One `Weak` less, whose pointer has the tag `tag`. The block of an `Rc` whose value has been
dropped ends with the last one. All `Rc`s together count as one `Weak`: if a `Weak` is dropped that
was not counted, the block ends, too. -/
def release_weak (h : Nat) (tag : Tag := 0) : Act Unit := do
  if !(← look (·.live (.HeapCell h))) then stuck .Dangling
  set_counts h fun c => { c with weak := c.weak - 1 }
  if (← look (·.counts h)).weak = 0 then free_cell h tag

/-- The last `Rc` ends: its value is dropped by `a`. All `Rc`s together count as one `Weak`, so
the block stays until that has been done, and longer if there is a `Weak`. -/
def release_last (h : Nat) (tag : Tag) (a : Act Unit) : Act Unit := do
  set_counts h fun c => { c with strong := 0 }
  then_always a (release_weak h tag)

/-- A pointer to a value of a type leads to all of a block that has the size and the
alignment of this type, and that is not of an `Rc`. -/
def Mem.whole_block (m : Mem) (p : Pointer) : Bool :=
  if (m.block p.root).any (·.counts.isSome) then false
  else if p.from_start && ((m.block p.root).any fun b => b.align.isNone && match p.elems, b.ty with
      | none, _ => true
      | some (_, n), .TyArray _ size => n = size
      | _, _ => false) then true
  else match m.place p with
    | some (t, 0) => (layout m.ge t).any fun l => m.extent p.root == (l.size, l.align)
    | _ => false

/-- `free_cell` for the target of a `Box`, or for all elements of a `Vec`. -/
def free_block (p : Pointer) : Act Unit := do
  match p.root with
  | .HeapCell h => if ← look fun m => m.live p.root && m.whole_block p then free_cell h p.tag else stuck .BadFree
  | _ => stuck .BadFree

/-- A `Ref` or `RefMut` ends that is counted at `c`. -/
def end_guard (m : Mut) (c : Pointer) : Act Unit := do
  match ← read_place c with
  | .VInt t n => write_place c (.VInt t (if m == .Mut then n + 1 else n - 1))
  | _ => stuck

/-- Drop the value at a place (`RL_Cleanup.release`). Rust has a function for this
(`drop_in_place`), which gets a `&mut` to the value; that is seen if an implementation of `Drop` runs
for a part of it. -/
def drop_at (d : Dropper) : Nat → Pointer → Act Unit
  | 0, _ => emit .ResTimeout
  | k + 1, p => do
    let v ← peek_place p
    let lent := fun (p : Pointer) (v : Val) (a : Pointer → Act Unit) => if lent_whole d v then d.lend p a else a p
    lent p v fun p => do
    let part := fun (p : Pointer) (f : Member) (x : Val) => if needs_drop d x then drop_at d k (p.sub f) else pure ()
    let parts := fun (p : Pointer) (vs : List Val) =>
      let first := (p.elems.map (·.1)).getD 0
      let whole := { p with elems := none }
      vs.zipIdx.foldr (fun (x, i) rest => then_always (part whole (.TupleIdx (first + i)) x) rest) (pure ())
    let fields := fun (fs : List (SymId × Val)) =>
      fs.foldr (fun (n, x) rest => then_always (part p (.NamedField n) x) rest) (pure ())
    let user := fun (c : AdtId) => match d.user c with
      | some run => run p
      | none => pure ()
    match v with
    | .VBox q => do
      modify_mem (·.forget_unowned { root := q.root })
      if ← look (·.live q.root) then then_always (drop_at d k q) (free_block q)
      else if ← look (·.never_there q.root) then pure ()
      -- What is dropped in it is lent first.
      else stuck (if builtin_copy (← look (·.ge)) (← target_type q) then .BadFree else .Dangling)
    | .VRc q => do
      let .HeapCell h := q.root | stuck .BadFree
      if !(← look (·.live q.root)) then stuck .Dangling
      if (← look (·.strong_count h)) = 0 then stuck .BadFree
      use_counters q
      if 1 < (← look (·.strong_count h)) then set_counts h fun c => { c with strong := c.strong - 1 }
      else release_last h q.tag (drop_at d k q)
    | .VWeak h => release_weak h
    | .VVec p n => do
      let all := p.take n
      if !(← look (·.live p.root)) then stuck .Dangling
      match ← peek_place all with
      | .VTuple vs => then_always (lent all (.VTuple vs) (parts · vs)) (free_block p)
      | _ => stuck .BadFree
    | .VGuard m _ c => end_guard m c
    | .VUnion c _ => user c
    | .VTuple vs => parts p vs
    | .VRefCell _ x => part p (.TupleIdx 1) x
    -- The implementation may have changed the value.
    | .VCtor c _ _ => then_always (user c) do
      match ← peek_place p with
      | .VCtor _ _ vs => parts p vs
      | _ => pure ()
    | .VStruct c _ _ => then_always (user c) do
      match ← peek_place p with
      | .VStruct _ _ fs => fields fs
      | _ => pure ()
    | .VClosure _ fs => fields fs
    | _ => pure ()

/-- `drop_in_place`. -/
def drop_place (d : Dropper) (p : Pointer) : Act Unit := do
  if needs_drop d (← peek_place p) then drop_at d d.fuel p else pure ()

/-! ## The end of a scope -/

/-- The storage of a slot ends. -/
def retire_slot (i : Nat) : Act Unit := fun m =>
  let a := Address.StackSlot i
  let m := { m with
    open_slots := m.open_slots.erase i
    borrows := if m.borrows.isEmpty then [] else m.borrows.filter (·.1 != a) }
  (.ResVal (), (m.without_padding a).set_entry a .Dead)

/-- `RL_Cleanup.cleanup_slot`: drop the value of a slot and end the slot. -/
def cleanup_slot (d : Dropper) (i : Nat) : Act Unit := do
  modify_mem (·.forget_unowned { root := .StackSlot i })
  match ← look (·.stack_slots[i]?) with
  | some (.Alive v) =>
    if needs_drop d v then then_always (drop_place d { root := .StackSlot i }) (retire_slot i) else retire_slot i
  | some .Moved => retire_slot i
  | _ => pure ()

/-- The slots from `n` on that have not ended, without those in `kept`; the last
one first. -/
def Mem.slots_from (m : Mem) (kept : List Nat) (n : Nat) : List Nat :=
  let slots := m.open_slots.takeWhile (n ≤ ·)
  if kept.isEmpty then slots else slots.filter (!kept.contains ·)

/-- `RL_Cleanup.cleanup_scope`. -/
def cleanup_slots (d : Dropper) : List Nat → Act Unit
  | [] => pure ()
  | i :: is => then_always (cleanup_slot d i) (cleanup_slots d is)

/-- `RL_Cleanup.cleanup_from`: end every slot from `n` on, in the reverse order
of their allocation, but for the temporaries that a `let` keeps. -/
def cleanup_from (d : Dropper) (n : Nat) : Act Unit := do
  cleanup_slots d (← look fun m => m.slots_from m.kept n)

/-- Go on with an outcome after some cleaning up. A panic in it takes the place
of the outcome. -/
def after {α : Type} (cleanup : Act Unit) (r : Outcome α) : Act α := fun m =>
  match cleanup m with
  | (.ResVal (), m) => (r, m)
  | (.ResPanic q, m) => (.ResPanic q, m)
  | (.ResStuck w, m) => (.ResStuck w, m)
  | (_, m) => (.ResTimeout, m)

/-- End the slots of a scope that began with slot `n`, whatever its outcome. (Not
inline: otherwise the memory from before the scope is kept until its end, and
every change of it copies the stack.) -/
@[noinline] def end_scope {α : Type} (d : Dropper) (n : Nat) : Outcome α × Mem → Outcome α × Mem
  | (.ResTimeout, m) => (.ResTimeout, m)
  | (.ResStuck w, m) => (.ResStuck w, m)
  | (r, m) => after (cleanup_from d n) r m

/-- `RL_Cleanup.local_scope`: the slots allocated by an action end with it,
however it ends. -/
def local_scope {α : Type} (d : Dropper) (a : Act α) : Act α := fun m =>
  end_scope d m.stack_slots.size (a m)

/-- The end of the scope of a `let`, which began with slot `n` and `kept`. -/
@[noinline] def end_let {α : Type} (d : Dropper) (vars : α → List Nat) (n : Nat) (kept : List Nat) :
    Outcome α × Mem → Outcome α × Mem
  | (.ResTimeout, m) => (.ResTimeout, m)
  | (.ResStuck w, m) => (.ResStuck w, m)
  | (r, m) =>
    let slots := match r with
      | .ResVal x => m.slots_from (vars x ++ m.kept) n
      | _ => m.slots_from kept n
    after (cleanup_slots d slots) r { m with kept }

/-- The scope of a `let` (`RL_Cleanup.end_let`): the slots allocated by the action
end with it, but for the variables, whose slots `vars` tells, and for the
temporaries that were kept for them. If the action is left before its end, all
slots end. -/
def let_scope {α : Type} (d : Dropper) (vars : α → List Nat) (a : Act α) : Act α := fun m =>
  end_let d vars m.stack_slots.size m.kept (a m)

/-- A temporary of type `t`; with `ext`, one that the `let` under way keeps. -/
def alloc_temp (ext : Bool) (t : Ty) (v : Val) : Act Pointer := fun m =>
  let n := m.stack_slots.size
  let s := value_slot v
  (.ResVal { root := .StackSlot n },
    { m with
      stack_slots := m.stack_slots.push s
      slot_blocks := m.slot_blocks.push { ty := t }
      open_slots := n :: m.open_slots
      kept := if ext then n :: m.kept else m.kept }.sorted_out (.StackSlot n) t s)

/-- The type of a value that is dropped, if the value tells it. -/
def dropped_type : Val → Ty
  | .VCtor c _ _ | .VStruct c _ _ => .TyAdt ⟨c.path, some c.path⟩ c.args
  | _ => .TyInfer

/-- `RL_Cleanup.discard`: drop a value that is in no place. -/
def discard (d : Dropper) (v : Val) : Act Unit := do
  if needs_drop d v then
    match (← alloc_slot (dropped_type v) (.Alive v)).root with
    | .StackSlot i => cleanup_slot d i
    | _ => pure ()
  else pure ()

/-- Run an action while a value is at hand that is in no place yet: it is
dropped if the action is left before its end. -/
def holding {α : Type} (d : Dropper) (v : Val) (a : Act α) : Act α := fun m =>
  match a m with
  | (.ResVal x, m) => (.ResVal x, m)
  | (.ResTimeout, m) => (.ResTimeout, m)
  | (.ResStuck w, m) => (.ResStuck w, m)
  | (r, m) => after (discard d v) r m

/-- `RL_Cleanup.assign_place`: drop what was at the place, then write. -/
def assign_place (d : Dropper) (p : Pointer) (v : Val) : Act Unit := do
  holding d v (drop_place d p)
  write_place p v

/-! ## The end of a call -/

/-- The access that the end of a call makes for the arguments that it protected. -/
def end_guards : List (Address × Tag) → Act Unit
  | [] => pure ()
  | (a, tag) :: rest => do
    let m ← get_mem
    match m.borrows.lookup a with
    | none => pure ()
    | some bs => do
      let bs ← require_v (bs.end_call m.active (m.exposed_tags a) tag) .Alias
      set_mem { m with borrows := m.borrows.map fun x => if x.1 = a then (x.1, bs) else x }
    end_guards rest

@[noinline] def end_call {α : Type} (outer : List (Address × Tag)) : Outcome α × Mem → Outcome α × Mem
  | (.ResTimeout, m) => (.ResTimeout, m)
  | (.ResStuck w, m) => (.ResStuck w, m)
  | (r, m) => after (end_guards m.guarded) r { m with guarded := outer }

/-- A call, with an end for the arguments that it protects. -/
def guarded_call {α : Type} (a : Act α) : Act α := fun m =>
  let outer := m.guarded
  end_call outer (a { m with guarded := [] })

/-- The pointer of a new `Rc` or `Weak` to the value of type `t` in the cell `h`. -/
def owner_pointer (t : Ty) (h : Nat) : Act Pointer := look (·.retype t { root := .HeapCell h })

/-! ## Numeric addresses -/

/-- The address of a pointer. -/
def address_number (p : Pointer) : Act Nat := do
  modify_mem (·.with_address p.root)
  require_v (← look (·.address p))

/-- The address of a function. -/
def function_cell (v : Val) : Act Pointer := do
  modify_mem (·.with_function v)
  require_v (← look (·.pointer_of v))

/-- A pointer becomes a number that may become a pointer again. -/
def expose_pointer (p : Pointer) : Act Nat := do
  let n ← address_number p
  if p.tag != ANY_TAG then
    modify_mem fun m => { m with exposed := (p.root, p.tag) :: m.exposed.filter (· != (p.root, p.tag)) }
  return n

/-- The pointer to a `t` at an address in a storage to which a pointer was exposed and that
has not ended, or at the end of one; otherwise, only an address, which may become one of a storage
when the pointer is moved. Rust leaves open which one of the exposed pointers it stands for
(`ANY_TAG`). `length`: that of a slice. -/
def from_exposed (t : Ty) (n : Nat) (length : Option Nat := none) : Act Val := do
  let found ← look fun m =>
    let near := (m.exposed.map (·.1)).eraseDups.filterMap fun a => do
      let start ← (← m.block a).address
      let size := (m.extent a).1
      let pointer := match length, t with
        | some k, .TySlice u => m.slice_at a ANY_TAG u (n - start) k
        | some k, _ => m.slice_at a ANY_TAG (.TyInt .U8) (n - start) k
        | none, _ => m.pointer_at a ANY_TAG t (n - start)
      if m.live a && start ≤ n && n ≤ start + size then some (decide (n < start + size), pointer) else none
    ((near.find? (·.1)).orElse fun _ => near.head?).map (·.2)
  return match found with
    | some p => .VPtr p
    | none => .VAddr n length true

/-! ## Borrows that nobody has -/

mutual

/-- The tags in a value, added to `s`. -/
def add_tags : Val → Std.HashSet Tag → Std.HashSet Tag
  | .VRef _ p, s | .VPtr p, s | .VBox p, s | .VRc p, s | .VVec p _, s => s.insert p.tag
  | .VGuard _ p c, s => (s.insert p.tag).insert c.tag
  | .VUnion _ bs, s | .VRaw bs, s => add_byte_tags bs s
  | .VTuple vs, s | .VCtor _ _ vs, s => add_all_tags vs s
  | .VStruct _ _ fs, s | .VClosure _ fs, s => add_field_tags fs s
  | .VManual v, s | .VMaybe v, s | .VRefCell _ v, s => add_tags v s
  | _, s => s

def add_all_tags : List Val → Std.HashSet Tag → Std.HashSet Tag
  | [], s => s
  | v :: vs, s => add_all_tags vs (add_tags v s)

def add_field_tags : List (SymId × Val) → Std.HashSet Tag → Std.HashSet Tag
  | [], s => s
  | (_, v) :: fs, s => add_field_tags fs (add_tags v s)

def add_byte_tags : List AByte → Std.HashSet Tag → Std.HashSet Tag
  | [], s => s
  | .Part v _ :: bs, s => add_byte_tags bs (add_tags v s)
  | _ :: bs, s => add_byte_tags bs s

end

/-- The tags in the memory. -/
def Mem.tags (m : Mem) : Std.HashSet Tag :=
  let add := fun (s : Std.HashSet Tag) (x : SlotState) => match x with
    | .Alive v => add_tags v s
    | _ => s
  let exposed := m.exposed.foldl (fun s x => s.insert x.2) {}
  let slots := m.open_slots.foldl (fun s i => add s (m.stack_slots.getD i .Dead)) exposed
  m.static_cells.foldl add (m.heap_cells.foldl add slots)

/-- The borrows without those made since the tag `first` that are not in `used`, are
not guarded, and that no other one was made from. -/
def Borrows.sweep (active : Guard → Bool) (first : Tag) (used : Std.HashSet Tag) (bs : Borrows) :
    Borrows × Std.HashSet Tag :=
  let (kept, used) := bs.foldl (fun (kept, used) b =>
    if b.tag < first || used.contains b.tag || b.guard.any active then (b :: kept, used.insert b.parent)
    else (kept, used)) ([], used)
  (kept.reverse, used)

/-- Forget borrows that can never be used again. This is called before every round of
a loop that began with the next tag `first`: a value that is in use outside of the
memory at that point is older than the loop, so all newer tags that are left are in
the memory. It changes no outcome; without it, a loop would get slower with every
round. It is only done when there are more than `limit` borrows of the loop, to be
worth a look at the whole memory; the result has the next limit. -/
def Mem.sweep (m : Mem) (first : Tag) (limit : Nat) : Mem × Nat :=
  let count := fun (m : Mem) => (m.borrows.map fun (_, bs) => bs.countP (first ≤ ·.tag)).sum
  if count m ≤ limit then (m, limit)
  else
    let (borrows, _) := m.borrows.foldr (fun (a, bs) (rest, used) =>
      let (bs, used) := bs.sweep m.active first used
      ((a, bs) :: rest, used)) ([], m.tags)
    let m := { m with borrows }
    (m, 16 + 2 * count m)

/-- Everything a run allocated has ended: what is checked at the end of a run
that returns. -/
def memory_clean (m : Mem) : Bool :=
  m.open_slots.isEmpty &&
    (m.heap_cells.all (· == .Dead) || m.heap_cells.zipIdx.all fun (s, h) => s == .Dead || m.no_block (.HeapCell h))

end RustLight
