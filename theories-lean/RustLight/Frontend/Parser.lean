import RustLight.Frontend.ParseExpr
import RustLight.Frontend.Attributes

/-! # Source files and crates: `theories/frontend/parser/Parser.thy` -/

namespace RustLight

/-- A module without its path: the items of a source text. -/
def parse_text (tab : Symtab) (source : List Char) : Option (Symtab × List Item) := do
  let tokens := drop_attributes true true true (← lex_text source)
  let tab' := intern_tokens tab tokens
  let fuel := ty_fuel tokens + 1
  let items ← read_module_items fuel (read_item fuel tab') tokens
  some (tab', items)

def intern_path (tab : Symtab) : List Bytes → Symtab × PathId
  | [] => (tab, [])
  | s :: ss =>
    let (next, i) := intern tab s
    let (final, path) := intern_path next ss
    (final, i :: path)

def parse_modules (tab : Symtab) : List (List Bytes × Bytes) → Option (Symtab × List Module)
  | [] => some (tab, [])
  | (name, source) :: sources => do
    let (tab', path) := intern_path tab name
    let (names, items) ← parse_text tab' (source_chars source)
    let (final, modules) ← parse_modules names sources
    some (final, ⟨path, items⟩ :: modules)

/-- A crate from its files, each with the path of its module. -/
def parse_crate (sources : List (List Bytes × Bytes)) : Option Crate :=
  (parse_modules initial_symtab sources).map fun (tab, modules) => ⟨tab, modules⟩

end RustLight
