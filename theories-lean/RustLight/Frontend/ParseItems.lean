import RustLight.Frontend.ParseExpr

/-!
# Items

`theories/frontend/Parse_Items.thy`. Lean only: statics, `const` and `unsafe`
functions, `unsafe` traits and implementations, methods with a default body.
-/

namespace RustSource
open Lexeme Delim LexKind

def read_vis : Reader Vis := fun ts =>
  if ty_starts (token_name "pub") ts then match ts.drop 1 with
    | Group Round [Atom NameTok "crate"] :: rest => some (.PubCrate, rest)
    | rest => some (.Pub, rest)
  else some (.Priv, ts)

/-! ## Attributes -/

def read_derive : List Lexeme → Option Derive
  | [Atom NameTok s] => [("Clone", Derive.DClone), ("Copy", .DCopy), ("PartialEq", .DPartialEq),
      ("Eq", .DEq), ("Debug", .DDebug)].lookup s
  | _ => none

def read_lint_path : List Lexeme → Option (List String)
  | [Atom NameTok n] => if ty_ident n then some [n] else none
  | Atom NameTok n :: Atom PunctTok sep :: more =>
    if ty_ident n && sep == "::" then (read_lint_path more).map (n :: ·) else none
  | _ => none

def read_lint_settings (tokens : List Lexeme) : Option LintSettings :=
  let paths := fun (args : List (List Lexeme)) => args.mapM read_lint_path
  let args := ty_csv tokens
  match args.getLast? with
  | some [Atom NameTok "reason", Atom PunctTok "=", s] => match read_lit s with
    | some (.LStr msg) => (paths args.dropLast).map (⟨·, some msg⟩)
    | _ => none
  | _ => (paths args).map (⟨·, none⟩)

def read_attr : List Lexeme → Option Attr
  | [Atom NameTok "inline"] => some .Inline
  | [Atom NameTok "derive", Group Round args] => ((ty_csv args).mapM read_derive).map .Derive
  | [Atom NameTok "allow", Group Round args] => (read_lint_settings args).map .Allow
  | [Atom NameTok "repr", Group Round args] => ((ty_csv args).mapM fun (a : List Lexeme) => match a with
      | [Atom NameTok n] =>
        if ["C", "transparent"].contains n || (int_types.lookup n).isSome then some n else none
      | _ => none).map .Repr
  | _ => none

def read_attrs : Nat → Reader (List Attr)
  | 0, _ => none
  | fuel + 1, Atom PunctTok "#" :: Group Square spec :: ts => do
    let a ← read_attr spec
    let (attrs, rest) ← read_attrs fuel ts
    some (a :: attrs, rest)
  | _ + 1, ts => some ([], ts)

def is_allow : Attr → Bool
  | .Allow _ => true
  | _ => false

/-- `#![allow(..)]` at the head of a module. -/
def read_module_lints : Reader (List LintSettings)
  | Atom PunctTok "#" :: Atom PunctTok "!" :: Group Square spec :: rest => match read_attr spec with
    | some (.Allow args) => (read_module_lints rest).map fun (xs, r) => (args :: xs, r)
    | _ => none
  | ts => some ([], ts)

def attributed_item (attrs : List Attr) (i : Item) : Item :=
  if attrs.isEmpty then i else .IAttributed attrs i

/-! ## Parts of items -/

def read_use_tree : Nat → Symtab → Reader UseTree
  | 0, _, _ => none
  | fuel + 1, tab, ts => match ts with
    | Group Curly body :: rest =>
      ((ty_csv body).mapM (whole (read_use_tree fuel tab))).map fun trees => (.UGroup trees, rest)
    | Atom PunctTok s :: rest =>
      if s == "*" then some (.UGlob, rest)
      else if s == "::" then do
        let root ← symbol tab ""
        (read_use_tree fuel tab rest).map fun (t, r) => (.UPath root t, r)
      else none
    | Atom NameTok s :: rest =>
      if ty_ident s then do
        let n ← symbol tab s
        if ty_starts (ty_sym "::") rest then
          (read_use_tree fuel tab (rest.drop 1)).map fun (t, r) => (.UPath n t, r)
        else if ty_starts (token_name "as") rest then
          (take_name tab (rest.drop 1)).map fun (r, tail) => (.URename n r, tail)
        else some (.UName n, rest)
      else none
    | _ => none

def tuple_field (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option (Vis × Ty) := do
  let (visibility, rest) ← read_vis ts
  (whole (read_type fuel tab) rest).map (visibility, ·)

def named_field (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option (Vis × SymId × Ty) := do
  let (visibility, rest) ← read_vis ts
  let (n, after) ← take_name tab rest
  let body ← after_token (ty_sym ":") after
  (whole (read_type fuel tab) body).map (visibility, n, ·)

def read_fields (fuel : Nat) (tab : Symtab) : Reader Fields
  | Group Round xs :: ts => ((ty_csv xs).mapM (tuple_field fuel tab)).map fun fs => (.FTuple fs, ts)
  | Group Curly xs :: ts => ((ty_csv xs).mapM (named_field fuel tab)).map fun fs => (.FNamed fs, ts)
  | ts => some (.FUnit, ts)

def read_variant (fuel : Nat) (tab : Symtab) (ts : List Lexeme) : Option (SymId × Fields) := do
  let (n, rest) ← take_name tab ts
  (whole (read_fields fuel tab) rest).map (n, ·)

def struct_tail (fuel : Nat) (tab : Symtab) : Reader (List Wpred × Fields) := fun ts =>
  let semicolon := after_token (ty_sym ";")
  match ts with
  | Group Round args :: tail => do
    let fields ← (ty_csv args).mapM (tuple_field fuel tab)
    let (ws, after) ← read_where fuel tab tail
    (semicolon after).map fun rest => ((ws, .FTuple fields), rest)
  | _ => do
    let (ws, after) ← read_where fuel tab ts
    match after with
    | Group Curly body :: rest =>
      ((ty_csv body).mapM (named_field fuel tab)).map fun fs => ((ws, .FNamed fs), rest)
    | _ => (semicolon after).map fun rest => ((ws, .FUnit), rest)

def read_fn_decl (fuel : Nat) (tab : Symtab) (attrs : List Attr) (v : Vis) : Reader FnDecl := fun ts => do
  let (sig, tail) ← read_signature fuel tab ts
  let (body, rest) ← take_block tail
  (read_rust_block (expression_fuel body) tab body).map fun b => (.mk attrs v sig b, rest)

def read_method (fuel : Nat) (tab : Symtab) : Reader FnDecl := fun ts => do
  let (attrs, rest) ← read_attrs fuel ts
  let (v, tail) ← read_vis rest
  read_fn_decl fuel tab attrs v tail

/-- A method of a trait: a signature, and the function if it has a body. -/
def read_trait_method (fuel : Nat) (tab : Symtab) : Reader (FnSig × Option FnDecl) := fun ts => do
  let (sig, tail) ← read_signature fuel tab ts
  match after_token (ty_sym ";") tail with
  | some rest => some ((sig, none), rest)
  | none => (read_fn_decl fuel tab [] .Priv ts).map fun (f, rest) => ((sig, some f), rest)

/-- What is in an implementation: a method, or `type n = t;`. -/
def read_impl_item (fuel : Nat) (tab : Symtab) : Reader (FnDecl ⊕ Wpred) := fun ts =>
  match ts with
  | Atom NameTok "type" :: rest => do
    let (n, r) ← take_name tab rest
    let (t, r) ← read_type fuel tab (← after_token (ty_sym "=") r)
    (after_token (ty_sym ";") r).map (.inr (assoc_type n t), ·)
  | _ => (read_method fuel tab ts).map fun (f, r) => (.inl f, r)

def read_many {α} : Nat → Reader α → List Lexeme → Option (List α)
  | 0, _, ts => if ts.isEmpty then some [] else none
  | fuel + 1, f, ts =>
    if ts.isEmpty then some []
    else do
      let (value, rest) ← f ts
      (read_many fuel f rest).map (value :: ·)

def read_module_items (fuel : Nat) (read : Reader Item) (ts : List Lexeme) : Option (List Item) := do
  let (attrs, rest) ← read_module_lints ts
  let items ← read_many fuel read rest
  some (if attrs.isEmpty then items else [.IModuleLints attrs items])

def read_impl_head (fuel : Nat) (tab : Symtab) : Reader (Option TraitId × Ty) := fun ts => do
  let (t, after) ← read_type fuel tab ts
  if ty_starts (token_name "for") after then match t with
    | .TyAdt p [] => (read_type fuel tab (after.drop 1)).map fun (u, r) => ((some p.written_path, u), r)
    | _ => none
  else some ((none, t), after)

/-! ## Items -/

def read_item : Nat → Symtab → Reader Item
  | 0, _, _ => none
  | fuel + 1, tab, ts => do
    let (attrs, rest) ← read_attrs (fuel + 1) ts
    let (v, tail) ← read_vis rest
    let (attrs, tail) : List Attr × List Lexeme := match tail with
      | Atom NameTok "unsafe" :: Atom NameTok word :: more =>
        if word == "impl" || word == "trait" then (attrs ++ [.Unsafe], Atom NameTok word :: more) else (attrs, tail)
      | _ => (attrs, tail)
    let Atom NameTok tag :: tokens := tail | none
    let ty := read_type fuel tab
    let name := take_name tab
    let generic := read_generics fuel tab
    let predicates := read_where fuel tab
    let semicolon := after_token (ty_sym ";")
    if (read_fn_word tail).isSome then (read_fn_decl fuel tab attrs v tail).map fun (f, r) => (.IFn f, r)
    else if tag == "struct" then do
      let (n, r) ← name tokens
      let ((gs, bs), r) ← generic r
      let ((ws, fs), more) ← struct_tail fuel tab r
      some (.IStruct attrs v n gs (bs ++ ws) fs, more)
    else if tag == "enum" then do
      let (n, r) ← name tokens
      let ((gs, bs), r) ← generic r
      let (ws, r) ← predicates r
      let (body, more) ← take_block r
      let variants ← (ty_csv body).mapM (read_variant fuel tab)
      some (.IEnum attrs v n gs (bs ++ ws) variants, more)
    else if tag == "use" && attrs.all is_allow then do
      let (tree, r) ← read_use_tree fuel tab tokens
      (semicolon r).map (attributed_item attrs (.IUse v tree), ·)
    else if tag == "mod" && attrs.all is_allow then do
      let (n, r) ← name tokens
      match r with
      | Group Curly body :: more => (read_module_items fuel (read_item fuel tab) body).map fun xs =>
          (attributed_item attrs (.IMod v n (some xs)), more)
      | _ => (semicolon r).map (attributed_item attrs (.IMod v n none), ·)
    else if tag == "impl" && v == .Priv then do
      let ((gs, bs), r) ← generic tokens
      let ((tr, t), r) ← read_impl_head fuel tab r
      let (ws, r) ← predicates r
      let (body, more) ← take_block r
      let fns ← read_many fuel (read_impl_item fuel tab) body
      let types := fns.filterMap (·.getRight?)
      guard (types.isEmpty || tr.isSome)
      some (.IImpl attrs gs tr t (bs ++ ws ++ types) (fns.filterMap (·.getLeft?)), more)
    else if tag == "trait" then do
      let (tr, r) ← read_path tab tokens
      let ((gs, ps), r) ← generic r
      let (bounds, r) ← if ty_starts (ty_sym ":") r then
          let (bs, suffix) := split_plain (token_name "where") (r.drop 1)
          let suite := bs.dropWhile (!header_end ·)
          (read_bounds fuel tab (bs.takeWhile (!header_end ·))).map (·, suite ++ suffix)
        else some ([], r)
      let (ws, r) ← predicates r
      let (body, more) ← take_block r
      let methods ← read_many fuel (read_trait_method fuel tab) body
      some (.ITrait attrs v tr gs bounds (ps ++ ws) (methods.map (·.1)) (methods.filterMap (·.2)), more)
    else if tag == "type" && attrs.all is_allow then do
      let (n, r) ← name tokens
      let ((gs, bs), r) ← generic r
      let (ws, r) ← predicates r
      let rhs ← after_token (ty_sym "=") r
      let (t, r) ← ty rhs
      (semicolon r).map (attributed_item attrs (.IAlias v n gs (bs ++ ws) t), ·)
    else if tag == "const" && attrs.all is_allow then do
      let (n, r) ← name tokens
      let ts ← after_token (ty_sym ":") r
      let (t, r) ← ty ts
      let rhs ← after_token (ty_sym "=") r
      let (e, r) ← read_expr (expression_fuel rhs) tab true 0 rhs
      (semicolon r).map (attributed_item attrs (.IConst v n t e), ·)
    else if tag == "static" then do
      let (m, r) := take_mut tokens
      let (n, r) ← name r
      let ts ← after_token (ty_sym ":") r
      let (t, r) ← ty ts
      let rhs ← after_token (ty_sym "=") r
      let (e, r) ← read_expr (expression_fuel rhs) tab true 0 rhs
      (semicolon r).map (.IStatic attrs v m n t e, ·)
    else none

end RustSource
