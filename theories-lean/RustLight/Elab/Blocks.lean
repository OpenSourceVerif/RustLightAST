import RustLight.Syntax.Traversal

/-!
# Items in blocks

Isabelle does not have this file. A block with items is a module without a name in
rustc: it sees what is declared around it. Here

    { struct S; fn f() {} .. }    becomes    { mod n; .. }

and the module `mod n { struct S; fn f() {} }` stands beside the function that the block
is in, or in the module of the block around it. The number `n` is outside of the table of
symbols. So the items are in the tables of the crate like all others;
`Genv.home` finds the names around the block.

A function whose blocks have no other items than functions stays as it is. Those are found
by `Genv.block_functions`, as in Isabelle.
-/

namespace RustLight

/-! ## The blocks of a function -/

/-- The blocks that are parts of the expression itself. -/
def own_blocks (e : Expr) : List Blk :=
  match e.kind with
  | .EBlock b | .ELoop b | .EWhile _ b | .EUnsafe b | .EConst b | .EFor _ _ b | .EIf _ b _ | .EIfLet _ _ b _
  | .EIfLetChain _ b _ => [b]
  | _ => []

def with_own_blocks (g : Blk → Blk) : EKind → EKind
  | .EBlock b => .EBlock (g b)
  | .ELoop b => .ELoop (g b)
  | .EWhile c b => .EWhile c (g b)
  | .EUnsafe b => .EUnsafe (g b)
  | .EConst b => .EConst (g b)
  | .EFor p e b => .EFor p e (g b)
  | .EIf c b alt => .EIf c (g b) alt
  | .EIfLet p e b alt => .EIfLet p e (g b) alt
  | .EIfLetChain cs b alt => .EIfLetChain cs (g b) alt
  | k => k

/-- The block without the statements that fail the test, also in the blocks in it. -/
def filter_stmts (keep : Stmt → Bool) (b : Blk) : Blk :=
  let here := fun (b : Blk) => Blk.mk (b.stmts.filter keep) b.tail
  here (map_blk (fun e => .mk (with_own_blocks here e.kind) (typeof_expr e)) b)

/-- The statements of a block and of the blocks in it. -/
def all_stmts (b : Blk) : List Stmt :=
  let here := fun (b : Blk) => b.stmts ++ b.stmts.flatMap fun s => match s with
    | .SLetElse _ _ _ els => els.stmts
    | _ => []
  here b ++ (fold_blk (fun e inner => (own_blocks e).flatMap here ++ inner.flatten) b).flatten

def is_local_fn : Stmt → Bool
  | .SLocalFn _ => true
  | _ => false

/-- There is another item than a function in the block, or in a function in it, or a test. The
fuel is for functions in functions. -/
def declares_items : Nat → Blk → Bool
  | 0, _ => false
  | k + 1, b => (all_stmts b).any fun s => match s with
    | .SLocalItem _ => true
    | .SLocalFn f => for_tests f.attrs || declares_items k f.body
    | _ => false

/-! ## One level of the tree -/

section
variable {M : Type → Type} [Monad M] (f : Expr → M Expr) (g : Blk → M Blk)

/-- `f` at every expression and `g` at every block that is a part of the node itself. -/
def visit_parts : EKind → M EKind
  | .ETuple es => return .ETuple (← es.mapM f)
  | .EArray es => return .EArray (← es.mapM f)
  | .ECtor p ts es => return .ECtor p ts (← es.mapM f)
  | .EStruct p ts fs => return .EStruct p ts (← fs.mapM fun (n, e) => return (n, ← f e))
  | .EField e m => return .EField (← f e) m
  | .EIndex a b => return .EIndex (← f a) (← f b)
  | .EUnOp op e => return .EUnOp op (← f e)
  | .EBinOp op a b => return .EBinOp op (← f a) (← f b)
  | .ECast e t => return .ECast (← f e) t
  | .EBorrow m e => return .EBorrow m (← f e)
  | .ECall e ts es => return .ECall (← f e) ts (← es.mapM f)
  | .EMethod e n ts es target => return .EMethod (← f e) n ts (← es.mapM f) target
  | .ETraitCall tr t n ts es => return .ETraitCall tr t n ts (← es.mapM f)
  | .EIdentity p ts e => return .EIdentity p ts (← f e)
  | .EBoxNew p e => return .EBoxNew p (← f e)
  | .ERcNew p e => return .ERcNew p (← f e)
  | .EClosure moved args ret e => return .EClosure moved args ret (← f e)
  | .EBlock b => return .EBlock (← g b)
  | .EIf c b alt => return .EIf (← f c) (← g b) (← alt.mapM f)
  | .EIfLet p e b alt => return .EIfLet p (← f e) (← g b) (← alt.mapM f)
  | .EIfLetChain cs b alt => return .EIfLetChain (← cs.mapM fun (p, e) => return (p, ← f e)) (← g b) (← alt.mapM f)
  | .EMatch e arms => return .EMatch (← f e) (← arms.mapM fun | .mk p c e => return .mk p (← c.mapM f) (← f e))
  | .ELoop b => return .ELoop (← g b)
  | .EWhile c b => return .EWhile (← f c) (← g b)
  | .EAssign a b => return .EAssign (← f a) (← f b)
  | .EAssignOp op a b => return .EAssignOp op (← f a) (← f b)
  | .EAddrOf m e => return .EAddrOf m (← f e)
  | .EUnsafe b => return .EUnsafe (← g b)
  | .EConst b => return .EConst (← g b)
  | .ERange lo hi k => return .ERange (← lo.mapM f) (← hi.mapM f) k
  | .ERepeat e n => return .ERepeat (← f e) n
  | .ERepeatOf e n => return .ERepeatOf (← f e) n
  | .EBuiltin h ts es => return .EBuiltin h ts (← es.mapM f)
  | .EBreak l e => return .EBreak l (← e.mapM f)
  | .EReturn e => return .EReturn (← e.mapM f)
  | .ELabeled l e => return .ELabeled l (← f e)
  | .ETry e => return .ETry (← f e)
  | .EFor p e b => return .EFor p (← f e) (← g b)
  | k => return k

def visit_stmt : Stmt → M Stmt
  | .SLet p t e => return .SLet p t (← e.mapM f)
  | .SExpr e semi => return .SExpr (← f e) semi
  | .SReturn e => return .SReturn (← e.mapM f)
  | .SLetElse p t e els => return .SLetElse p t (← f e) (← g els)
  | s => return s

end

/-! ## Moving the items -/

/-- The state is the next number of a module, and the modules made so far for the place
around. -/
abbrev Lift := StateM (Nat × List Item)

def stmt_item : Stmt → Option Item
  | .SLocalFn f => some (.IFn f)
  | .SLocalItem i => some i
  | _ => none

/-- The item is only there for tests. -/
def is_test : Item → Bool
  | .IFn f => for_tests f.attrs
  | .IStruct a _ _ _ _ _ | .IUnion a _ _ _ _ _ | .IEnum a _ _ _ _ _ | .ITrait a _ _ _ _ _ _ _
  | .IImpl a _ _ _ _ _ | .IStatic a _ _ _ _ _ | .IAttributed a _ => for_tests a
  | .IDiscriminants _ i => is_test i
  | _ => false

def without_tests (items : List Item) : List Item := items.filter (!is_test ·)

/-- Items, and after them the modules for the blocks in them. -/
def with_modules (act : Lift (List Item)) : Lift (List Item) := do
  let (n, around) ← get
  set (n, ([] : List Item))
  let items ← act
  let (n, modules) ← get
  set (n, around)
  return items ++ modules

mutual

def lift_expr : Nat → Expr → Lift Expr
  | 0, e => return e
  | k + 1, .mk node t => return .mk (← visit_parts (lift_expr k) (lift_blk k) node) t

def lift_blk : Nat → Blk → Lift Blk
  | 0, b => return b
  | k + 1, b => do
    let items := without_tests (b.stmts.filterMap stmt_item)
    let rest := do
      let ss ← (b.stmts.filter (stmt_item · |>.isNone)).mapM (visit_stmt (lift_expr k) (lift_blk k))
      return Blk.mk ss (← b.tail.mapM (lift_expr k))
    if items.isEmpty then rest
    else
      let (n, around) ← get
      set (n + 1, ([] : List Item))
      let b ← rest
      let items ← items.mapM (lift_item k)
      let (next, inner) ← get
      set (next, around ++ [.IMod .Priv n (some (items ++ inner))])
      return .mk (.SLocalItem (.IMod .Priv n none) :: b.stmts) b.tail

def lift_decl : Nat → FnDecl → Lift FnDecl
  | 0, f => return f
  | k + 1, .mk attrs v sig b => return .mk attrs v sig (← if declares_items (k + 1) b then lift_blk k b else pure b)

def lift_item : Nat → Item → Lift Item
  | 0, i => return i
  | k + 1, i =>
    let value := fun e => if declares_items (k + 1) (.mk [] (some e)) then lift_expr k e else pure e
    match i with
    | .IFn f => return .IFn (← lift_decl k f)
    | .IImpl attrs gs tr t ws fs => return .IImpl attrs gs tr t ws (← (fs.filter (!for_tests ·.attrs)).mapM (lift_decl k))
    | .ITrait attrs v tr gs bs ws sigs fs => return .ITrait attrs v tr gs bs ws sigs (← fs.mapM (lift_decl k))
    | .IConst v n t e => return .IConst v n t (← value e)
    | .IStatic attrs v m n t e => return .IStatic attrs v m n t (← value e)
    | .IMod v n (some items) => return .IMod v n (some (← with_modules ((without_tests items).mapM (lift_item k))))
    | .IAttributed attrs i => return .IAttributed attrs (← lift_item k i)
    | .IDiscriminants values i => return .IDiscriminants (← values.mapM fun (n, e) => return (n, ← value e)) i
    | .IModuleLints lints items => return .IModuleLints lints (← (without_tests items).mapM (lift_item k))
    | i => return i

end

/-- The modules of a crate, without tests and without items in blocks. The numbers from `first` on are free. -/
def lift_items (first : Nat) (modules : List Module) : List Module :=
  let lift := fun (md : Module) => do
    return { md with items := ← with_modules ((without_tests md.items).mapM (lift_item 100000)) }
  ((modules.mapM lift : Lift (List Module)).run (first, [])).1

/-! ## The numbers of the closures

Each closure expression of a program has a number, since each has a type of its own. Until
the types are inferred `TyConst n` stands where its type will be. -/

mutual

def number_expr : Nat → Expr → StateM Nat Expr
  | 0, e => return e
  | k + 1, .mk node t => do
    let node ← visit_parts (number_expr k) (number_blk k) node
    if !(node matches .EClosure _ _ _ _) then return .mk node t
    return .mk node (some (.TyConst (← modifyGet fun n => (n, n + 1))))

def number_blk : Nat → Blk → StateM Nat Blk
  | 0, b => return b
  | k + 1, b => do
    let ss ← b.stmts.mapM fun s => match s with
      | .SLocalFn f => return .SLocalFn (← number_decl k f)
      | s => visit_stmt (number_expr k) (number_blk k) s
    return .mk ss (← b.tail.mapM (number_expr k))

def number_decl : Nat → FnDecl → StateM Nat FnDecl
  | 0, f => return f
  | k + 1, .mk attrs v sig b => return .mk attrs v sig (← number_blk k b)

end

def number_item : Nat → Item → StateM Nat Item
  | 0, i => return i
  | k + 1, i =>
    let decls := fun (fs : List FnDecl) => fs.mapM (number_decl k)
    match i with
    | .IFn f => return .IFn (← number_decl k f)
    | .IImpl attrs gs tr t ws fs => return .IImpl attrs gs tr t ws (← decls fs)
    | .ITrait attrs v tr gs bs ws sigs fs => return .ITrait attrs v tr gs bs ws sigs (← decls fs)
    | .IConst v n t e => return .IConst v n t (← number_expr k e)
    | .IStatic attrs v m n t e => return .IStatic attrs v m n t (← number_expr k e)
    | .IMod v n (some items) => return .IMod v n (some (← items.mapM (number_item k)))
    | .IAttributed attrs i => return .IAttributed attrs (← number_item k i)
    | .IModuleLints lints items => return .IModuleLints lints (← items.mapM (number_item k))
    | i => return i

def number_items (items : List Item) : StateM Nat (List Item) := items.mapM (number_item 100000)

end RustLight
