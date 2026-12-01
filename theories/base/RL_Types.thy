theory RL_Types
  imports RL_Ident
begin

datatype int_ty = U8 | U16 | U32 | U64 | U128 | Usize
                | I8 | I16 | I32 | I64 | I128 | Isize

datatype ty =
    TyUnit | TyBool | TyInt int_ty | TyBigInt | TyStr | TyNever
  | TyTuple "ty list" | TyRef "lt option" mut ty | TyBox ty | TyRc ty
  | TyDynFn "ty list" ty | TyPhantom ty | TyAdt path_id "ty list"
  | TySlice ty | TyArray ty nat | TyVar tyvar_id | TySelf | TyInfer

end
