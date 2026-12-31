import RustLight.Memory.Store

/-!
# The bytes of a value

Isabelle has nothing of this. Memory holds values as trees. `encode` makes the bytes of a value of a
type, `decode_with` a value from bytes, by the layout of the type (`Memory/Layout.lean`). Of a value that
only a range of bytes is wanted from, the smallest part around the range is taken apart (`around`).
-/

namespace RustLight

/-! ## The bytes of a value -/

/-- The low bytes of a number in two's complement, the lowest first. -/
def number_bytes (size : Nat) (n : Int) : List UInt8 :=
  (List.range size).map fun i => ((n / 2 ^ (8 * i)) % 256).toNat.toUInt8

def bytes_number (bs : List UInt8) : Nat := bs.foldr (fun b n => b.toNat + 256 * n) 0

/-- The bytes of a value without parts. -/
def leaf_bytes (t : Ty) (size : Nat) : Val → List AByte
  | .VInt _ n => (number_bytes size n).map .Byte
  | .VBool b => (number_bytes size (if b then 1 else 0)).map .Byte
  -- `Weak::new` has an address that no other pointer has.
  | .VAddr n none _ => (number_bytes size (if t matches .TyLib .Weak _ then -1 else n)).map .Byte
  | .VAddr n (some length) _ => (number_bytes 8 n ++ number_bytes 8 length).map .Byte
  | .VUnit => []
  | v => (List.range size).map (.Part v ·)

/-- The bytes with `new` in place of those from `o` on. -/
def splice (bs : List AByte) (o : Nat) (new : List AByte) : List AByte :=
  bs.take o ++ new ++ bs.drop (o + new.length)

def shape_with (ge : Genv) : Nat → Ty → Option Val → Option (Layout × Shape)
  | 0, _, _ => none
  | k + 1, t, v =>
    let parts := fun (opts : ReprOpts) (kind : Arrangement) (ms : List Member) (ts : List Ty) (vs : List Val)
        (make : List Val → Val) => do
      let ls ← (ts.zip vs).mapM fun (t, v) => (shape_with ge k t (some v)).map (·.1)
      let (l, os) := fields_layout opts kind ls
      some (l, Shape.Parts (parts_from ms ts os ls) make)
    match t, v with
    | .TyDynFn _ _, some (.VClosure code captures) =>
      parts {} .Sized (captures.map (.NamedField ·.1)) code.types (captures.map (·.2)) fun vs =>
        .VClosure code ((captures.map (·.1)).zip vs)
    | .TyDynFn _ _, some (.VFunction _) => (shape ge t).orElse fun _ => some ({ size := 0 }, .Leaf)
    | _, _ => (shape ge t).orElse fun _ => match t, v with
      | .TyTuple ts, some (.VTuple vs) => parts {} .Tail ((List.range ts.length).map .TupleIdx) ts vs .VTuple
      | .TyAdt p us, some v => do
        let q ← p.resolved_path
        let .IStruct _ _ _ _ _ _ ← ge.adt_table.lookup q | none
        let (fs, ts, _) ← applied_ctor ge q us
        let ms := field_members fs
        parts (repr_of ge q) .Sized ms ts (← ms.mapM (field_value v)) (constructor_of ⟨q, canon_tys us⟩ none fs)
      | _, _ => none

/-- The shape of the value `v` of type `t`. A `dyn Fn` does not say what the closure has
captured; then the value tells it. -/
def shape_at (ge : Genv) (t : Ty) (v : Option Val) : Option (Layout × Shape) := shape_with ge (type_fuel ge t) t v

/-- The name of the variant that a value has. -/
def variant_name : Val → Option SymId
  | .VCtor _ n _ => some n
  | .VStruct _ q _ => some (last_name q)
  | _ => none

/-- The parts that a value has: those of its variant, for an enum. -/
def Shape.parts (s : Shape) (v : Option Val) : List Part :=
  match s with
  | .Parts ps _ => ps
  | .Variants _ vs => ((v.bind variant_name).bind fun n => (vs.find? (·.1 == n)).map (·.2.2.1)).getD []
  | _ => []

/-- The bytes that tell the variant: their offset and the number there, if there is one. -/
def Variation.told (tag : Variation) (i : Nat) (d : Int) : Option (Nat × Nat × Int) :=
  match tag with
  | .Single _ => none
  | .Number size => some (0, size, d)
  | .Niche offset size rest first _ start _ _ => if i = rest then none else some (offset, size, (start : Int) + i - first)

/-- The bytes of the value `v` of type `t`. Bytes between the parts have no value. -/
def encode (ge : Genv) : Nat → Ty → Val → Option (List AByte)
  | 0, _, _ => none
  | k + 1, t, v => do
    let (l, s) ← shape_at ge t (some v)
    let blank := List.replicate l.size AByte.Uninit
    let with_parts := (s.parts (some v)).foldlM (fun bs p => do
      return splice bs p.offset (← encode ge k p.ty (← field_value v p.member))) blank
    match v, s with
    | .VHole, _ => some blank
    | .VRaw bs, _ | .VUnion _ bs, _ => if bs.length = l.size then some bs else none
    | v, .Leaf => some (leaf_bytes t l.size v)
    | .VTuple vs, .Items u _ => (vs.mapM (encode ge k u)).map List.flatten
    | _, .Parts _ _ => with_parts
    | v, .Variants tag vs => do
      let bs ← with_parts
      let n ← variant_name v
      let i ← vs.findIdx? (·.1 == n)
      let (_, d, _) ← vs[i]?
      match tag.told i d with
      | some (o, size, n) => some (splice bs o ((number_bytes size n).map .Byte))
      | none => some bs
    | _, _ => none

/-! ## A value from bytes -/

/-- How bytes that belong to a pointer are read: `number`: as a byte of its address;
`pointer`: as a pointer of the given type; `slice`: as a pointer to a slice, with a length
that did not come with the pointer.

`keep`: in a `MaybeUninit`, an enum stays bytes if something is written where its variant has
nothing; `inside`: this is in a `MaybeUninit`. -/
structure ByteReader where
  number : AByte → Option UInt8
  pointer : Ty → Val → Option Val
  slice : Ty → Val → Nat → Option Val
  keep : Bool := false
  inside : Bool := false

/-- Bytes of a pointer stay what they are, and are no number. -/
def ByteReader.strict (r : ByteReader) : ByteReader :=
  { r with number := fun b => match b with
    | .Byte b => some b
    | _ => none }

/-- For the shape of a value only. What a pointer leads to is not looked at. -/
def plain_reader : ByteReader where
  number | .Byte b => some b | _ => none
  pointer _ v := some v
  slice _ v _ := some v

/-- The bytes are those of one value that is no number. (The first 8 of a pointer to a slice
are those of a pointer to its first element.) -/
def whole_part (bs : List AByte) : Option Val :=
  match bs with
  | .Part v 0 :: _ => if bs.zipIdx.all fun (b, i) => match b with
      | .Part w j => i == j && w == v
      | _ => false
    then some v else none
  | _ => none

/-- A value without parts; `none` if the bytes are not valid for the type. -/
def leaf_value (r : ByteReader) (t : Ty) (bs : List AByte) : Option Val :=
  let number := (bs.mapM r.number).map bytes_number
  match t with
  | .TyUnit | .TyPhantom _ => some .VUnit
  | .TyBool => number.bind fun n => if n ≤ 1 then some (.VBool (n = 1)) else none
  | .TyChar => number.bind fun n =>
    if n < 0xd800 || (0xdfff < n && n ≤ 0x10ffff) then some (.VInt .U32 n) else none
  | .TyInt i => number.map fun n => .VInt i (cast_int i n)
  | .TyNever => none
  | _ => match whole_part bs with
    | some v => r.pointer t v
    | none =>
      let slice := if bs.length = 16 then do
          r.slice t (← whole_part (bs.take 8)) (bytes_number (← (bs.drop 8).mapM r.number))
        else none
      let address := fun (u : Ty) (n : Nat) => match u with
        | .TySlice _ | .TyStr => some (Val.VAddr (n % 2 ^ 64) (some (n / 2 ^ 64)))
        | .TyDynFn _ _ => none
        | _ => some (.VAddr n)
      slice.orElse fun _ => match t with
      | .TyPtr _ u => number.bind (address u)
      | .TyLib .NonNull u => number.bind fun n => if n % 2 ^ 64 = 0 then none else address u n
      | .TyFn _ _ _ => number.bind fun n => if n = 0 then none else some (.VAddr n)
      | .TyLib .Weak _ => number.bind fun n => if n = 2 ^ 64 - 1 then some (.VAddr 0) else none
      | _ => none

/-- The bytes that tell the variant. -/
def Variation.bytes (tag : Variation) (bs : List AByte) : List AByte :=
  match tag with
  | .Single _ => bs
  | .Number size => bs.take size
  | .Niche o size .. => (bs.drop o).take size

/-- The variant that the bytes tell. -/
def Variation.find (r : ByteReader) (tag : Variation) (ds : List Int) (bs : List AByte) : Option Nat :=
  let read := fun (o size : Nat) => (((bs.drop o).take size).mapM r.number).map bytes_number
  match tag with
  | .Single i => some i
  | .Number size => (read 0 size).bind fun n => ds.findIdx? fun d => (d % (2 : Int) ^ (8 * size)).toNat == n
  | .Niche o size rest first last start lo hi =>
    if (bs.drop o).take size |>.any (· matches .Uninit) then none
    else match read o size with
      | none => some rest
      | some n =>
        let i := (n + 2 ^ (8 * size) - start) % 2 ^ (8 * size)
        if i ≤ last - first then if first + i = rest then none else some (first + i)
        else if (if lo ≤ hi then lo ≤ n && n ≤ hi else lo ≤ n || n ≤ hi) then some rest else none

/-- Mark the bytes that a value of type `t` at the offset `o` can have, whatever its
variant is: all but the padding. -/
def mark_data (ge : Genv) : Nat → Ty → Nat → List Bool → List Bool
  | 0, _, _, known => known
  | k + 1, t, o, known =>
    let mark := fun (o n : Nat) (known : List Bool) => known.take o ++ List.replicate n true ++ known.drop (o + n)
    let parts := fun (ps : List Part) known => ps.foldl (fun known p => mark_data ge k p.ty (o + p.offset) known) known
    match shape ge t with
    | none => known
    | some (l, s) => match s with
      | .Leaf => mark o l.size known
      | .Items u size => (List.range (if size = 0 then 0 else l.size / size)).foldl
          (fun known i => mark_data ge k u (o + i * size) known) known
      | .Parts ps _ => parts ps known
      | .Variants tag vs =>
        let known := match tag with
          | .Single _ => known
          | .Number size => mark o size known
          | .Niche at_ size .. => mark (o + at_) size known
        vs.foldl (fun known (_, _, ps, _) => parts ps known) known
      | .Union _ fs => fs.foldl (fun known (_, u) => mark_data ge k u o known) known

/-- Something is written where the variant with the parts `ps` has nothing, but another one has. -/
def more_than_variant (ge : Genv) (k : Nat) (t : Ty) (l : Layout) (tag : Variation) (ps : List Part) (bs : List AByte) : Bool :=
  let nothing := List.replicate l.size false
  let here := (ps.foldl (fun known p => mark_data ge k p.ty p.offset known) nothing).zip
    (match tag with
      | .Single _ => nothing
      | .Number size => (List.range l.size).map (· < size)
      | .Niche o size .. => (List.range l.size).map fun i => o ≤ i && i < o + size)
  ((bs.zip (mark_data ge (k + 1) t 0 nothing)).zip here).any fun ((b, any), (part, tag)) =>
    any && !part && !tag && !(b matches .Uninit)

/-- The value of type `t` that the bytes are. Bytes that are no value become a
`VRaw`, or a `VHole` if nothing was ever written; so an array or a struct may have
parts that are values, and others that are not. In a `MaybeUninit` a byte of a pointer
stays one, also if the type is a number. A union has only the bytes that are data of one
of its fields. -/
def decode_with (r : ByteReader) (ge : Genv) : Nat → Ty → List AByte → Val
  | 0, _, bs => .VRaw bs
  | k + 1, t, bs =>
    let raw := if !bs.isEmpty && bs.all (· matches .Uninit) then .VHole else .VRaw bs
    match shape ge t with
    | none => raw
    | some (l, s) =>
      let r := if t matches .TyLib .MaybeUninit _ then { r.strict with inside := r.keep } else r
      if bs.length ≠ l.size then raw else
      let part := fun (p : Part) => decode_with r ge k p.ty ((bs.drop p.offset).take p.size)
      match s with
      | .Leaf => (leaf_value r (carrier_type t) bs).getD raw
      | .Items u size =>
        let n := match t with
          | .TyArray _ n => n
          | _ => 0
        if raw == .VHole then .VTuple (List.replicate n (decode_with r ge k u (List.replicate size .Uninit)))
        else .VTuple ((List.range n).map fun i => decode_with r ge k u ((bs.drop (i * size)).take size))
      | .Parts ps make => make (ps.map part)
      | .Variants tag vs => match (tag.find r (vs.map (·.2.1)) bs).bind (vs[·]?) with
        | some (_, _, ps, make) =>
          if r.inside && more_than_variant ge k t l tag ps bs then raw
          else match make (ps.map part) with
            | .VHole => raw
            | v => v
        | none => raw
      | .Union adt fs =>
        let data := fs.foldl (fun (known : List Bool) (_, u) => mark_data ge k u 0 known) (List.replicate l.size false)
        .VUnion adt ((bs.zip data).map fun (b, known) => if known then b else .Uninit)

/-- Uninitialised memory of a type: the parts of an array, a tuple or a struct may
be written one by one. -/
def uninit_of (ge : Genv) (t : Ty) : Val :=
  match size_of ge t with
  | some n => decode_with plain_reader ge (type_fuel ge t) t (List.replicate n .Uninit)
  | none => .VHole

/-! ## A range of bytes in a value -/

/-- The smallest part of a value that has a range of bytes: a path to it, or to an
array and a range of its elements; its type and its value; and the offset of the range
in it. -/
structure Around where
  path : List Member
  elems : Option (Nat × Nat)
  ty : Ty
  value : Val
  offset : Nat

/-- The part around the `n` bytes from `o` on, in the value `v` of type `t`. The bytes
that tell the variant of an enum belong to the whole enum. -/
def around (ge : Genv) : Nat → Ty → Val → Nat → Nat → List Member → Around
  | 0, t, v, o, _, path => ⟨path.reverse, none, t, v, o⟩
  | k + 1, t, v, o, n, path =>
    let here : Around := ⟨path.reverse, none, t, v, o⟩
    match shape_at ge t (some v) with
    | some (_, .Items u size) =>
      if size = 0 then here
      else
        let a := o / size
        let b := (o + n + size - 1) / size
        if b ≤ a + 1 then match field_value v (.TupleIdx a) with
          | some x => around ge k u x (o - a * size) n (.TupleIdx a :: path)
          | none => here
        else match elements a (b - a) v with
          | some x => ⟨path.reverse, some (a, b - a), .TyArray u (b - a), x, o - a * size⟩
          | none => here
    | some (_, s) =>
      let telling := match s with
        | .Variants (.Number size) _ => decide (o < size)
        | .Variants (.Niche start size ..) _ => o < start + size && start < o + n
        | _ => false
      if telling then here
      else match (s.parts (some v)).find? fun p => p.offset ≤ o && o + n ≤ p.offset + p.size && 0 < p.size with
        | some p => match field_value v p.member with
          | some x => around ge k p.ty x (o - p.offset) n (p.member :: path)
          | none => here
        | none => here
    | none => here

/-- The bytes between the parts of a value, and those that tell the variant of an enum, for
the aliasing rules. -/
def PADDING : SymId := 2 ^ 33

/-- The name for the numbers of owners in front of the value of an `Rc`. -/
def COUNTERS : SymId := 2 ^ 33 + 1

/-- The bytes of a value of `size` bytes that belong to none of its parts, as ranges. -/
def gaps_between (size : Nat) (ps : List Part) : List (Nat × Nat) :=
  let ps := (ps.filter (0 < ·.size)).mergeSort fun p q => p.offset ≤ q.offset
  let (gaps, reached) := ps.foldl (fun (gaps, reached) p =>
    (if reached < p.offset then (reached, p.offset) :: gaps else gaps, max reached (p.offset + p.size))) ([], 0)
  if reached < size then (reached, size) :: gaps else gaps

/-- The parts of a value of type `t` that `n` bytes from `o` on cover. For the bytes
of a value without parts it is the `Items` below it. An enum has the parts of the variant
that it is now. -/
def ways_of (ge : Genv) : Nat → Ty → Option Val → Nat → Nat → List Way
  | 0, _, _, _, _ => [[]]
  | k + 1, t, v, o, n =>
    let below := fun (f : Member) (u : Ty) (o n : Nat) =>
      (ways_of ge k u (v.bind (field_value · f)) o n).map (Step.of f :: ·)
    match shape_at ge t v with
    | none => [[]]
    | some (l, s) =>
      if n = 0 then [] else if o = 0 && l.size ≤ n then [[]]
      else match s with
      | .Leaf | .Union _ _ => [[.Items o (o + n)]]
      | .Items u size =>
        if size = 0 then []
        else
          let a := o / size
          let first := (o + size - 1) / size
          let last := (o + n) / size
          if last < first then below (.TupleIdx a) u (o - a * size) n
          else (if a < first then below (.TupleIdx a) u (o - a * size) (first * size - o) else []) ++
            (if first < last then [[.Items first last]] else []) ++
            (if last * size < o + n then below (.TupleIdx last) u 0 (o + n - last * size) else [])
      | _ =>
        let ps := (s.parts v).filter (0 < ·.size)
        let inside := ps.flatMap fun p =>
          let lo := max o p.offset
          let hi := min (o + n) (p.offset + p.size)
          if lo < hi then below p.member p.ty (lo - p.offset) (hi - lo) else []
        inside ++ (gaps_between l.size ps).filterMap fun (a, b) =>
          if max a o < min b (o + n) then some [.Field PADDING, .Items (max a o) (min b (o + n))] else none

/-- The bytes that a part of a value of type `t` at the offset `o` has, as ranges. -/
def way_bytes (ge : Genv) : Way → Ty → Nat → List (Nat × Nat)
  | [], t, o => [(o, (size_of ge t).getD 0)]
  | .Items a b :: way, .TyArray u n, o =>
    let size := (size_of ge u).getD 0
    ((List.range (min b n)).drop a).flatMap fun i => way_bytes ge way u (o + i * size)
  | s :: way, t, o => match shape ge t with
    | some (l, .Parts ps _) =>
      if s = .Field PADDING then (gaps_between l.size ps).map fun (a, b) => (o + a, b - a)
      else ((ps.find? (Step.of ·.member == s)).map fun p => way_bytes ge way p.ty (o + p.offset)).getD []
    | _ => []

end RustLight
