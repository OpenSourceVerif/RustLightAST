import RustLight.WholeCrate.Fragment
import RustLight.WholeCrate.Erase
import RustLight.Elab.Resolve

/-!
# The names of a whole crate

The last part of `theories/elab/RL_Resolve.thy`: all items of a crate of the monomorphic fragment.
-/

namespace RustLight

def resolve_fields (ge : Genv) (m : PathId) : Fields → Fresh Fields
  | .FUnit => return .FUnit
  | .FTuple fs => return .FTuple (← fs.mapM fun (v, t) => return (v, ← resolved_ty ge m t))
  | .FNamed fs => return .FNamed (← fs.mapM fun (v, n, t) => return (v, n, ← resolved_ty ge m t))

def resolve_leaf (ge : Genv) (m : PathId) : Item → Fresh Item
  | .IFn f => return .IFn (← resolve_function ge m f)
  | .IConst v n t e => do
    let u ← resolved_ty ge m t
    return .IConst v n u (← resolve_expr (body_fuel (expr_size e)) ge m [] e)
  | .IEnum a v n g w vs => return .IEnum a v n g w (← vs.mapM fun (s, fs) => return (s, ← resolve_fields ge m fs))
  | .IStruct a v n g w fs => return .IStruct a v n g w (← resolve_fields ge m fs)
  | .IAlias v n g w t => return .IAlias v n g w (← resolved_ty ge m t)
  | .IUse v u => return .IUse v u
  | .IMod v n none => return .IMod v n none
  | .IImpl a [] none t [] fs => do
    let u ← resolved_ty ge m t
    return .IImpl a [] none u [] (← fs.mapM (resolve_function ge m))
  | _ => throw "the item is not in the monomorphic fragment"

mutual

def resolve_item (ge : Genv) (m : PathId) : Item → Fresh Item
  | .IMod v n (some xs) => return .IMod v n (some (← resolve_items ge (m ++ [n]) xs))
  | .IAttributed attrs x => return .IAttributed attrs (← resolve_item ge m x)
  | .IModuleLints lints xs => return .IModuleLints lints (← resolve_items ge m xs)
  | i => resolve_leaf ge m i

def resolve_items (ge : Genv) (m : PathId) : List Item → Fresh (List Item)
  | [] => return []
  | i :: is => return (← resolve_item ge m i) :: (← resolve_items ge m is)

end

def resolve_modules (ge : Genv) (c : Crate) : Elab Crate := do
  if !wf_mono c then throw "the crate is not in the monomorphic fragment"
  if !distinct ((value_paths ge).map (·.1)) || !distinct (ge.use_table.map (·.1)) then
    throw "two items have the same name"
  let (ms, _) ← (c.modules.mapM fun (md : Module) => do
    let items ← resolve_items ge md.path md.items
    return ({ md with items := items } : Module)).run 0
  return { c with modules := ms }

/-- The crate with all its names resolved. -/
def resolve_crate (ge : Genv) (c : Crate) : Elab Crate := do
  let c' ← resolve_modules ge c
  if same_source c c' then return c' else throw "resolution has changed the source"

end RustLight
