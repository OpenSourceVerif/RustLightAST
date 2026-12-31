theory RL_Values
  imports "../elab/RL_Instances"
begin

type_synonym slot_id = nat
type_synonym heap_id = nat
datatype address = StackSlot slot_id | HeapCell heap_id
datatype place = Place address "member list"

text \<open>A closure stores its checked body, lexical module, instantiation, borrowed field IDs, Copy eligibility and
  parameters. Environment fields are indexed by resolved binder IDs.\<close>
datatype closure_code = ClosureCode path_id ty_context "ast_index list" bool "(pat \<times> ty) list" expr

datatype rval = VUnit | VBool bool | VInt int_ty int | VBigInt int | VStr "byte list"
  | VTuple "rval list" | VCtor path_id sym_id "rval list"
  | VStruct path_id "(sym_id \<times> rval) list"
  | VRef mut place | VBox heap_id | VRc heap_id | VFunction path_id
  | VInstance path_id "ty list" | VClosure closure_code "(ast_index \<times> rval) list"
  | VHole

text \<open>VHole marks a moved field inside a partially initialized aggregate.
  It cannot be returned by a successful whole-value read.\<close>

primrec intact :: "rval \<Rightarrow> bool" where
  "intact VUnit = True" | "intact (VBool _) = True" | "intact (VInt _ _) = True"
| "intact (VBigInt _) = True"
| "intact (VStr _) = True" | "intact (VTuple xs) = list_all id (map intact xs)"
| "intact (VCtor _ _ xs) = list_all id (map intact xs)"
| "intact (VStruct _ fs) = list_all snd (map (map_prod id intact) fs)"
| "intact (VRef _ _) = True" | "intact (VBox _) = True" | "intact (VRc _) = True"
| "intact (VInstance _ _) = True"
| "intact (VClosure _ fs) = list_all snd (map (map_prod id intact) fs)"
| "intact (VFunction _) = True" | "intact VHole = False"

fun copy_ty where
  "copy_ty ge (TyDynFn _ _) = False"
| "copy_ty ge t = builtin_copy ge t"

end
