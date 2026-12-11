theory RL_Types
  imports RL_Ident
begin

datatype int_ty = U8 | U16 | U32 | U64 | U128 | Usize
                | I8 | I16 | I32 | I64 | I128 | Isize

datatype container_kind = CBox | CRc | CPhantom

datatype ty =
    TyUnit | TyBool | TyInt int_ty | TyBigInt | TyStr | TyNever
  | TyTuple "ty list" | TyRef "lt option" mut ty | TyBox ty | TyRc ty
  | TyDynFn "ty list" ty | TyPhantom ty | TyAdt path_ref "ty list"
  | TySlice ty | TyArray ty nat | TyVar tyvar_id | TySelf | TyInfer
  | TyContainer path_id container_kind ty

fun container_type :: "container_kind \<Rightarrow> ty \<Rightarrow> ty" where
  "container_type CBox t = TyBox t"
| "container_type CRc t = TyRc t"
| "container_type CPhantom t = TyPhantom t"

end
