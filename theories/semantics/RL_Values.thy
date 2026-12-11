theory RL_Values
  imports "../elab/RL_Typing"
begin

type_synonym slot_id = nat
type_synonym heap_id = nat
datatype address = StackSlot slot_id | HeapCell heap_id
datatype place = Place address "member list"

datatype rval = VUnit | VBool bool | VInt int_ty int | VStr "byte list"
  | VTuple "rval list" | VCtor path_id sym_id "rval list"
  | VStruct path_id "(sym_id \<times> rval) list"
  | VRef mut place | VBox heap_id | VRc heap_id | VFunction path_id
  | VHole

text \<open>VHole marks a moved field inside a partially initialized aggregate.
  It cannot be returned by a successful whole-value read.\<close>

primrec intact :: "rval \<Rightarrow> bool" where
  "intact VUnit = True" | "intact (VBool _) = True" | "intact (VInt _ _) = True"
| "intact (VStr _) = True" | "intact (VTuple xs) = list_all id (map intact xs)"
| "intact (VCtor _ _ xs) = list_all id (map intact xs)"
| "intact (VStruct _ fs) = list_all snd (map (map_prod id intact) fs)"
| "intact (VRef _ _) = True" | "intact (VBox _) = True" | "intact (VRc _) = True"
| "intact (VFunction _) = True" | "intact VHole = False"

fun copy_ty :: "genv \<Rightarrow> ty \<Rightarrow> bool" where
  "copy_ty ge TyUnit = True" | "copy_ty ge TyBool = True" | "copy_ty ge (TyInt _) = True"
| "copy_ty ge (TyRef _ Shared _) = True" | "copy_ty ge (TyTuple ts) = list_all (copy_ty ge) ts"
| "copy_ty ge (TyAdt p []) = (case Option.bind (resolved_path p) (map_of (adt_table ge)) of
      None \<Rightarrow> False | Some i \<Rightarrow> derives DCopy i)"
| "copy_ty ge (TyDynFn _ _) = True"
| "copy_ty ge _ = False"

end
