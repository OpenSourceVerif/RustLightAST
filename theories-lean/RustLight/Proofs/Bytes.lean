import RustLight.Proofs.Memory

/-!
# Values as bytes

What a program sees of a value through a pointer to another type (`Memory/Encode.lean`, `Memory/Bytes.lean`):

* a number is what its bytes tell, whatever the pointer was that wrote or reads them
  (`read_int_bytes`, `read_bool_bytes`, `decode_encode_int`);
* a pointer stays the same pointer, with its tag (`read_pointer_bytes`, `read_pointer_same`);
* bytes that were never written are no number and no pointer (`decode_blank`), so what was
  moved out of a place of such a type cannot be read again (`scalar_after_move`);
* a write to a range of bytes is read back there and changes no other byte
  (`splice_same`, `splice_other`).
-/

namespace RustLight

/-! ## Numbers -/

theorem number_bytes_length (size : Nat) (n : Int) : (number_bytes size n).length = size := by simp [number_bytes]

theorem number_bytes_succ (size : Nat) (n : Int) :
    number_bytes (size + 1) n = (n % 256).toNat.toUInt8 :: number_bytes size (n / 256) := by
  simp only [number_bytes, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    have : n / 256 / 2 ^ (8 * i) = n / 2 ^ (8 * (i + 1)) := by
      rw [Int.ediv_ediv_of_nonneg (by decide), show 8 * (i + 1) = 8 + 8 * i by omega, Int.pow_add]
      rfl
    simp [this]

theorem emod_split (n b c : Int) (hb : 0 ≤ b) : n % (b * c) = n % b + b * (n / b % c) := by
  rw [Int.emod_def n (b * c), Int.emod_def n b, Int.emod_def (n / b) c, Int.ediv_ediv_of_nonneg hb]
  grind

/-- The bytes of a number tell it, up to what does not fit in them. -/
theorem bytes_number_bytes (size : Nat) (n : Int) : (bytes_number (number_bytes size n) : Int) = n % 2 ^ (8 * size) := by
  induction size generalizing n with
  | zero => simp [number_bytes, bytes_number, Int.emod_one]
  | succ size ih =>
    have byte : ((n % 256).toNat.toUInt8.toNat : Int) = n % 256 := by
      have low := Int.emod_nonneg n (show (256 : Int) ≠ 0 by decide)
      have high := Int.emod_lt_of_pos n (show (0 : Int) < 256 by decide)
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    have step : bytes_number (number_bytes (size + 1) n) =
        (n % 256).toNat.toUInt8.toNat + 256 * bytes_number (number_bytes size (n / 256)) := by
      rw [number_bytes_succ]; rfl
    rw [step, Int.natCast_add, Int.natCast_mul, byte, ih, show 8 * (size + 1) = 8 + 8 * size by omega, Int.pow_add]
    exact (emod_split _ _ _ (by decide)).symm

/-- How a pointer is read does not matter for bytes that belong to none. -/
def ByteReader.Plain (r : ByteReader) : Prop := ∀ b, r.number (.Byte b) = some b

theorem plain_reader_plain : plain_reader.Plain := fun _ => rfl
theorem mem_reader_plain (m : Mem) : m.reader.Plain := fun _ => rfl
theorem strict_plain (r : ByteReader) : r.strict.Plain := fun _ => rfl

theorem read_numbers {r : ByteReader} (h : r.Plain) (bs : List UInt8) : (bs.map AByte.Byte).mapM r.number = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [List.mapM_cons, h b, ih]

theorem cast_int_low (i : IntTy) (n : Int) : cast_int i (n % 2 ^ width i) = cast_int i n := by
  unfold cast_int
  split
  · have := Int.emod_bmod n (2 ^ width i)
    simpa using this
  · exact Int.emod_emod_of_dvd n (Int.dvd_refl _)

theorem cast_int_in_range {i : IntTy} {n : Int} (h : in_range i n = true) : cast_int i n = n := by
  cases i <;> simp [in_range, low_int, high_int, cast_int, width, signed_ty, Int.bmod] at h ⊢ <;> omega

/-- A number is read back from its bytes. -/
theorem read_int_bytes {r : ByteReader} (h : r.Plain) {i : IntTy} {n : Int} (range : in_range i n = true) :
    leaf_value r (.TyInt i) (leaf_bytes (.TyInt i) (width i / 8) (.VInt i n)) = some (.VInt i n) := by
  have size : 8 * (width i / 8) = width i := by cases i <;> rfl
  have number := bytes_number_bytes (width i / 8) n
  simp [leaf_value, leaf_bytes, read_numbers h, number, size, cast_int_low, cast_int_in_range range]

theorem read_bool_bytes {r : ByteReader} (h : r.Plain) (b : Bool) :
    leaf_value r .TyBool (leaf_bytes .TyBool 1 (.VBool b)) = some (.VBool b) := by
  have one : ∀ x, r.number (.Byte x) = some x := h
  cases b <;> simp [leaf_value, leaf_bytes, number_bytes, one, bytes_number]

/-! ## Pointers -/

theorem whole_part_bytes (v : Val) (n : Nat) (same : (v == v) = true) :
    whole_part ((List.range (n + 1)).map (AByte.Part v ·)) = some v := by
  have all : ((List.range (n + 1)).map (AByte.Part v ·)).zipIdx.all (fun (b, i) => match b with
      | .Part w j => i == j && w == v
      | _ => false) = true := by
    simp only [List.all_eq_true]
    intro (b, i) hb
    rw [List.mem_zipIdx_iff_getElem?] at hb
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    have : j = i := by
      rw [List.getElem?_eq_some_iff] at hj
      obtain ⟨_, hj⟩ := hj
      simpa using hj.symm
    simp [this, same]
  rw [List.range_succ_eq_map, List.map_cons] at all ⊢
  exact ite_eq_left all

/-- The bytes of a pointer are read as a pointer, with all that is known of it: its
storage, its path and its tag. `r.pointer` changes only the type of its target. (`same`
is a premise since the comparison that Lean derives for `Val` cannot be unfolded.) -/
theorem read_pointer_bytes {r : ByteReader} {m : Mut} {u : Ty} {v : Val} (n : Nat) (same : (v == v) = true) :
    leaf_value r (.TyPtr m u) ((List.range (n + 1)).map (.Part v ·)) = r.pointer (.TyPtr m u) v := by
  simp [leaf_value, whole_part_bytes v n same]

/-- A pointer that is written and read as a pointer to the same type is the same. Raw pointers do
not name variants of enums (`Mem.raw`). -/
theorem read_pointer_same (m : Mem) {k : Mut} {u : Ty} {p : Pointer} {o : Int} (n : Nat) (self : (Val.VPtr p == Val.VPtr p) = true)
    (plain : p.variants = []) (place : m.place p = some (u, o)) (thin : is_fat u = false) (same : same_ty u u = true) :
    leaf_value m.reader (.TyPtr k u) ((List.range (n + 1)).map (.Part (.VPtr p) ·)) = some (.VPtr p) := by
  rw [read_pointer_bytes n self]
  have kept : m.retype u p = p := by
    have : m.same_bytes p = p := by simp [Mem.same_bytes, Mem.in_its_variants, plain]
    simp only [Mem.retype, this]
    split <;> simp_all [is_fat]
  simp only [Mem.reader, Mem.pointer_value, Mem.pointer_of, value_pointer]
  clear place same plain
  cases u <;> simp [is_fat] at thin ⊢ <;> exact kept

/-! ## Bytes that were never written -/

/-- The types whose values are written as a whole, and have at least one byte. -/
def is_scalar : Ty → Bool
  | .TyInt _ | .TyBool | .TyChar | .TyPtr _ _ | .TyRef _ _ _ | .TyBox _ | .TyRc _ | .TyFn _ _ _ => true
  | _ => false

theorem read_blank {r : ByteReader} (hr : r.number .Uninit = none) {t : Ty} (n : Nat)
    (scalar : is_scalar t = true) :
    leaf_value r t (List.replicate (n + 1) .Uninit) = none := by
  have none_ : (List.replicate (n + 1) AByte.Uninit).mapM r.number = none := by simp [List.replicate_succ, hr]
  have part : ∀ n, whole_part (List.replicate n .Uninit) = none := by
    intro n; cases n <;> simp [List.replicate_succ, whole_part]
  cases t <;> simp [is_scalar] at scalar <;> simp [leaf_value, none_, part]

/-! ## A range of bytes -/

/-- What is written to a range is there. -/
theorem splice_same (bs new : List AByte) (o : Nat) (h : o + new.length ≤ bs.length) :
    ((splice bs o new).drop o).take new.length = new := by
  simp [splice, Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) h)]

/-- No other byte changes. -/
theorem splice_other (bs new : List AByte) (o i : Nat) (h : o + new.length ≤ bs.length) (hi : i < o ∨ o + new.length ≤ i) :
    (splice bs o new)[i]? = bs[i]? := by
  have low : min o bs.length = o := Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) h)
  simp only [splice, List.getElem?_append, List.length_append, List.length_take, low, List.getElem?_take, List.getElem?_drop]
  rcases hi with hi | hi
  · simp [hi, Nat.lt_of_lt_of_le hi (Nat.le_add_right o new.length)]
  · have a : ¬ i < o + new.length := by omega
    simp only [a, ite_false]
    congr 1; omega

theorem splice_length (bs new : List AByte) (o : Nat) (h : o + new.length ≤ bs.length) : (splice bs o new).length = bs.length := by
  simp [splice]; omega

/-! ## Types without parts -/

theorem type_fuel_pos (ge : Genv) (t : Ty) : ∃ k, type_fuel ge t = k + 1 := ⟨_, rfl⟩

/-- The value has bytes of its own. -/
def is_leaf_value : Val → Bool
  | .VHole | .VRaw _ | .VUnion _ _ => false
  | _ => true

theorem shape_at_leaf {ge : Genv} {t : Ty} {l : Layout} (h : shape ge t = some (l, .Leaf)) (v : Val) (f : ∀ ts u, t ≠ .TyDynFn ts u) :
    shape_at ge t (some v) = some (l, .Leaf) := by
  obtain ⟨k, hk⟩ := type_fuel_pos ge t
  simp only [shape_at, hk, shape_with]
  split
  · exact absurd rfl (f _ _)
  · exact absurd rfl (f _ _)
  · simp [h]

theorem encode_leaf (m : Mem) {t : Ty} {l : Layout} (h : shape m.ge t = some (l, .Leaf)) (f : ∀ ts u, t ≠ .TyDynFn ts u)
    {v : Val} (hv : is_leaf_value v = true) : m.encode t v = some (leaf_bytes t l.size v) := by
  obtain ⟨k, hk⟩ := type_fuel_pos m.ge t
  simp only [Mem.encode, hk, encode, shape_at_leaf h v f]
  cases v <;> simp [is_leaf_value] at hv ⊢

theorem carrier_type_same {t : Ty} (f : ∀ ts u, t ≠ .TyDynFn ts u) : carrier_type t = t := by
  unfold carrier_type
  split <;> first | rfl | exact absurd rfl (f _ _)

theorem decode_leaf (m : Mem) {t : Ty} {l : Layout} (h : shape m.ge t = some (l, .Leaf)) (f : ∀ u, t ≠ .TyLib .MaybeUninit u)
    (c : ∀ ts u, t ≠ .TyDynFn ts u) {bs : List AByte} (len : bs.length = l.size) {v : Val} (hv : leaf_value m.reader t bs = some v) : m.decode t bs = v := by
  obtain ⟨k, hk⟩ := type_fuel_pos m.ge t
  simp only [Mem.decode, Mem.decode_with, hk, decode_with, h, carrier_type_same c]
  split
  · split <;> simp_all
  · simp_all

theorem shape_int (ge : Genv) (i : IntTy) : shape ge (.TyInt i) = some (number_layout (width i / 8), .Leaf) := by
  obtain ⟨k, hk⟩ := type_fuel_pos ge (.TyInt i)
  simp [shape, hk, shape_of]

/-- A number that is written through one pointer and read as the same type through
another one, at any time, is the same. -/
theorem decode_encode_int (m m' : Mem) {i : IntTy} {n : Int} (range : in_range i n = true) {bs : List AByte}
    (h : m.encode (.TyInt i) (.VInt i n) = some bs) : m'.decode (.TyInt i) bs = .VInt i n := by
  rw [encode_leaf m (shape_int _ i) (by simp) rfl, Option.some.injEq] at h
  subst h
  refine decode_leaf m' (shape_int _ i) (by simp) (by simp) ?_ (read_int_bytes (mem_reader_plain m') range)
  simp [leaf_bytes, number_bytes_length, number_layout]

theorem shape_scalar (ge : Genv) {t : Ty} (h : is_scalar t = true) :
    ∃ l n, shape ge t = some (l, .Leaf) ∧ l.size = n + 1 := by
  obtain ⟨k, hk⟩ := type_fuel_pos ge t
  have fat : ∀ b u, ∃ n, (pointer_layout b u).size = n + 1 := fun b u => by
    unfold pointer_layout; split <;> exact ⟨_, rfl⟩
  cases t <;> simp [is_scalar] at h <;> simp only [shape, hk, shape_of]
  case TyInt i => exact ⟨_, width i / 8 - 1, rfl, by cases i <;> rfl⟩
  case TyBool | TyChar | TyFn => exact ⟨_, _, rfl, rfl⟩
  all_goals exact ⟨_, _, rfl, (fat _ _).choose_spec⟩

/-- A place of such a type whose bytes were never written, or whose value was moved out,
has no value: `flaw` says so, and every read is stuck (`read_after_move`). -/
theorem decode_blank (m m' : Mem) {t : Ty} (h : is_scalar t = true) {bs : List AByte} (hb : m.encode t .VHole = some bs) :
    flaw (m'.decode t bs) = some .Uninit := by
  obtain ⟨k, hk⟩ := type_fuel_pos m.ge t
  obtain ⟨l, n, hl, size⟩ := shape_scalar m.ge h
  have f : ∀ ts u, t ≠ .TyDynFn ts u := by rintro _ _ rfl; simp [is_scalar] at h
  simp only [Mem.encode, hk, encode, shape_at_leaf hl .VHole f] at hb
  simp only [bind, Option.bind_some, Option.some.injEq] at hb
  subst hb
  obtain ⟨k', hk'⟩ := type_fuel_pos m'.ge t
  obtain ⟨l', _, hl', _⟩ := shape_scalar m'.ge h
  have hole : m'.decode t (List.replicate l.size .Uninit) = .VHole := by
    rw [size]
    simp only [Mem.decode, Mem.decode_with, hk', decode_with, hl', carrier_type_same f]
    split
    · simp [List.replicate_succ]
    · rw [read_blank (by split <;> rfl) n h]
      simp [List.replicate_succ]
  simp [hole, flaw]

/-- `second_move_is_stuck` for these types: nothing can be read where a number, a
reference or a `Box` was moved out, so no `Box` is there twice. -/
theorem scalar_after_move {m m' : Mem} {p : Pointer} {old v new : Val} (r : m.root_value p.root = some old)
    (typed : p.view = none) (e : p.elems = none) (no : no_state p.path old) (h : replace_at p.path old .VHole = some new)
    (mv : move_place p m = (.ResVal v, m')) (scalar : is_scalar (m'.type_at p) = true) :
    ∃ why, (read_place p m').1 = .ResStuck why :=
  read_after_move r typed e no h mv fun bs hb => by simp [decode_blank m' (m'.with_addresses bs) scalar hb]

end RustLight
