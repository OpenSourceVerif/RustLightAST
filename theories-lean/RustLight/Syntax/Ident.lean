import RustLight.Syntax.IntTy

/-!
# Identifiers

`theories/base/RL_Ident.thy`. A symbol is the position of its spelling in the
table of the crate, which starts with the names the language itself knows.

One difference: an index is a `Nat` and not a 64-bit word, so the tests for the
end of the index space (`checked_index`, `index_next`) are not needed.
-/

namespace RustLight

abbrev SymId := Nat
abbrev PathId := List SymId
abbrev TyvarId := SymId
abbrev TraitId := PathId

/-- A path as written, and the item it means once names are resolved. -/
structure PathRef where
  written_path : PathId
  resolved_path : Option PathId := none
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev source_path (p : PathId) : PathRef := ⟨p, none⟩

/-- `Raw`: a name before resolution. `Local s uid`: a local variable, made
unique by `uid`. -/
inductive Name
  | Raw (s : SymId)
  | Local (s : SymId) (uid : Nat)
  | Global (s : SymId) (p : PathId)
  | Gen (uid : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Mut
  | Shared
  | Mut
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Vis
  | Priv
  | Pub
  | PubCrate
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Lt
  | LtStatic
  | LtAnon
  | LtNamed (s : SymId)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Member
  | NamedField (s : SymId)
  | TupleIdx (n : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Derive
  | DClone | DCopy | DPartialEq | DEq | DPartialOrd | DOrd | DHash | DDefault | DDebug
  deriving Repr, BEq, DecidableEq

structure LintSettings where
  paths : List (List String)
  reason : Option (List UInt8)
  deriving Repr, BEq, DecidableEq

/-- What is asked for in `#[repr(..)]`. `packed` is `ReprPacked 1`. -/
inductive ReprHint
  | ReprRust | ReprC | ReprTransparent
  | ReprPacked (n : Nat)
  | ReprAlign (n : Nat)
  | ReprInt (i : IntTy)
  deriving Repr, BEq, DecidableEq

/-- Lean only: `Unsafe` is no attribute in Rust, but the word before `impl` and
`trait`; `Repr` is `#[repr(..)]`, which `repr_of` in `Elab/Env.lean` reads; `NoMangle` is
`#[no_mangle]`, or `#[unsafe(no_mangle)]`. -/
inductive Attr
  | Derive (ds : List Derive)
  | Inline
  | TestAttr
  | CfgTest
  | Allow (s : LintSettings)
  | Unsafe
  | Repr (hints : List ReprHint)
  | NoMangle (unsf : Bool)
  deriving Repr, BEq, DecidableEq

/-- `#[test]` and `#[cfg(test)]`: the item is only there when the crate is built for its tests. -/
def for_tests (attrs : List Attr) : Bool := attrs.any fun a => a matches .TestAttr | .CfgTest

/-! ## The symbol table -/

abbrev Bytes := List UInt8

/-- The spellings, by symbol. -/
abbrev Symtab := Array Bytes

def spelling (tab : Symtab) (i : SymId) : Option Bytes := tab[i]?

def lookup_symbol (tab : Symtab) (name : Bytes) : Option SymId := tab.findIdx? (· == name)

/-- The symbol of a spelling, which is added to the table if it is new. -/
def intern (tab : Symtab) (name : Bytes) : Symtab × SymId :=
  match lookup_symbol tab name with
  | some i => (tab, i)
  | none => (tab.push name, tab.size)

def bytes_of_string (s : String) : Bytes := s.toUTF8.toList

def SYM_CLONE : SymId := 0
def SYM_COPY : SymId := 1
def SYM_BOX : SymId := 2
def SYM_RC : SymId := 3
def SYM_IDENTITY : SymId := 4

def initial_symtab : Symtab := #["clone", "Copy", "Box", "Rc", "identity"].map bytes_of_string

/-- A symbol as text, for messages. -/
def show_symbol (tab : Symtab) (s : SymId) : String :=
  match spelling tab s with
  | some bs => String.ofList (bs.map fun b => Char.ofNat b.toNat)
  | none => s!"?{s}"

end RustLight
