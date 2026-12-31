import RustLight.Frontend.ParseItems

/-!
# Attributes without a meaning here

Lean only. Lints, hints for the code generator and for the formatter, and documentation say
nothing about what a program does. They are taken out of the tokens where Rust allows
them, and the parser does not see them. `#[allow(..)]` and `#[inline]` of an item, and
`#![allow(..)]` of a module, are in the tree and stay.

The lints are not checked: a program that breaks a `#[deny(..)]` is accepted.
-/

namespace RustLight
open Lexeme Delim LexKind

def lint_levels : List String := ["allow", "expect", "warn", "deny", "forbid"]

def is_lint : List Lexeme → Bool
  | [Atom NameTok level, Group Round args] => lint_levels.contains level && (read_lint_settings args).isSome
  | _ => false

def skip_attributes : List Lexeme → List Lexeme
  | Atom PunctTok "#" :: Group Square _ :: ts => skip_attributes ts
  | ts => ts

/-- The word of the item that has the attributes: `fn` for each function. It is `|` for a
closure, and nothing for a field, a variant, a statement or another expression. -/
def attributed_word (ts : List Lexeme) : Option String :=
  let rest := match skip_attributes ts with
    | Atom NameTok "pub" :: Group Round [Atom NameTok _] :: more => more
    | Atom NameTok "pub" :: more => more
    | more => more
  match read_fn_word rest, rest with
  | some (_, Atom NameTok _ :: _), _ => some "fn"
  | _, Atom NameTok "unsafe" :: Atom NameTok s :: _ => if ["impl", "trait"].contains s then some s else none
  | _, Atom NameTok "union" :: Atom NameTok _ :: _ => some "union"
  | _, Atom NameTok "const" :: Group Curly _ :: _ => none
  | _, Atom NameTok s :: _ =>
    if ["struct", "enum", "impl", "type", "use", "trait", "mod", "static", "const"].contains s then some s
    else if s == "move" then some "|" else none
  | _, Atom PunctTok s :: _ => if s == "|" || s == "||" then some "|" else none
  | _, _ => none

/-- An attribute without a meaning that may stand before `word`. -/
def without_meaning (word : Option String) (spec : List Lexeme) : Bool :=
  match spec with
  | Atom NameTok s :: Atom PunctTok "::" :: _ =>
    ["clippy", "diagnostic"].contains s || spec == [Atom NameTok "rustfmt", Atom PunctTok "::", Atom NameTok "skip"]
  | [Atom NameTok "inline", Group Round [Atom NameTok s]] =>
    ["always", "never"].contains s && (word == some "fn" || word == some "|")
  | Atom NameTok s :: more =>
    if s == "allow" then is_lint spec && (word.isNone || word == some "|")
    else if s == "inline" then more.isEmpty && word == some "|"
    else if s == "track_caller" then more.isEmpty && word == some "fn"
    else if s == "non_exhaustive" then more.isEmpty && (word == some "struct" || word == some "enum")
    else if s == "cold" || s == "automatically_derived" then more.isEmpty
    else if s == "doc" then !more.isEmpty
    else is_lint spec || s == "must_use" || s == "deprecated"
  | _ => false

/-- `#![..]` without a meaning. In a module `#![allow(..)]` stays. -/
def inner_without_meaning (items : Bool) (spec : List Lexeme) : Bool :=
  match spec with
  | Atom NameTok "feature" :: [Group Round _] => true
  | Atom NameTok "doc" :: more => !more.isEmpty
  | Atom NameTok "allow" :: _ => is_lint spec && !items
  | _ => is_lint spec

/-- After such a token an attribute may stand. -/
def before_attribute : Lexeme → Bool
  | Atom PunctTok s => [",", ";", "=", "=>", "<"].contains s
  | Group Curly _ => true
  | _ => false

/-- The tokens without the attributes that have no meaning. `items` says whether the tokens
are the items of a module, `start` whether an attribute may stand here, and `inner` whether
`#![..]` may. -/
def drop_attributes : (items start inner : Bool) → List Lexeme → List Lexeme
  | items, start, inner, Atom PunctTok "#" :: Atom PunctTok "!" :: Group Square spec :: ts =>
    let rest := drop_attributes items start inner ts
    if inner && inner_without_meaning items spec then rest
    else Atom PunctTok "#" :: Atom PunctTok "!" :: Group Square spec :: rest
  | items, start, _, Atom PunctTok "#" :: Group Square spec :: ts =>
    let rest := drop_attributes items start false ts
    let next := skip_attributes ts
    let ends := next.isEmpty || ty_starts (ty_sym ",") next || ty_starts (ty_sym ";") next
    if start && !ends && without_meaning (attributed_word ts) spec then rest
    else Atom PunctTok "#" :: Group Square spec :: rest
  | _, _, _, Atom NameTok "mod" :: Atom NameTok n :: Group Curly body :: ts =>
    Atom NameTok "mod" :: Atom NameTok n :: Group Curly (drop_attributes true true true body) ::
      drop_attributes false true false ts
  | _, _, _, Group d body :: ts =>
    Group d (drop_attributes false true (d == Curly) body) :: drop_attributes false (d == Curly) false ts
  | _, _, _, t :: ts => t :: drop_attributes false (before_attribute t) false ts
  | _, _, _, [] => []

end RustLight
