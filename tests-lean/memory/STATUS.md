# 内存模型的测试结果

由 `python3 tests-lean/memory.py` 生成，不要手改。每个用例应有的结果由 rustc 1.94.0 和 Miri（Tree Borrows）确认，记在 [expected.json](expected.json) 里；再从同一份源码在 Lean 里运行。

| 种类 | 文件 | 用例 | 通过 | 通过的条件 |
| --- | --- | --- | --- | --- |
| 正常运行 | 65 | 324 | 322 | 返回值或 panic 的信息和 rustc 相同 |
| 未定义行为 | 20 | 87 | 87 | 运行时报告同一种未定义行为 |
| 应当拒绝 | 21 | 181 | 181 | 运行之前拒绝，错误码和 rustc 相同 |

## A. 静态内存

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [A_leak](A_leak.rs) | 正常运行 | 2/2 |  |
| [A_promoted](A_promoted.rs) | 正常运行 | 6/6 |  |
| [A_static](A_static.rs) | 正常运行 | 5/5 |  |
| [A_static__rejected](A_static__rejected.rs) | 应当拒绝 | 5/5 |  |
| [A_static__ub](A_static__ub.rs) | 未定义行为 | 5/5 |  |
| [A_static_local](A_static_local.rs) | 正常运行 | 1/1 |  |
| [A_static_mut](A_static_mut.rs) | 正常运行 | 2/2 |  |
| [A_static_mut_pointer](A_static_mut_pointer.rs) | 正常运行 | 3/3 |  |

## B. 切片

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [B_range](B_range.rs) | 正常运行 | 4/4 |  |
| [B_slice__rejected](B_slice__rejected.rs) | 应当拒绝 | 3/3 |  |
| [B_slice_panic](B_slice_panic.rs) | 正常运行 | 5/5 |  |
| [B_slice_pattern](B_slice_pattern.rs) | 正常运行 | 3/3 |  |
| [B_slice_raw](B_slice_raw.rs) | 正常运行 | 2/2 |  |
| [B_slice_raw__ub](B_slice_raw__ub.rs) | 未定义行为 | 3/3 |  |
| [B_split](B_split.rs) | 正常运行 | 2/2 |  |
| [B_sub_slice](B_sub_slice.rs) | 正常运行 | 7/7 |  |

## C. 裸指针

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [C_bounds__ub](C_bounds__ub.rs) | 未定义行为 | 8/8 |  |
| [C_box_raw](C_box_raw.rs) | 正常运行 | 2/2 |  |
| [C_dangling__ub](C_dangling__ub.rs) | 未定义行为 | 7/7 |  |
| [C_free__ub](C_free__ub.rs) | 未定义行为 | 4/4 |  |
| [C_list](C_list.rs) | 正常运行 | 3/3 |  |
| [C_nonnull](C_nonnull.rs) | 正常运行 | 3/3 |  |
| [C_ptr_functions](C_ptr_functions.rs) | 正常运行 | 5/5 |  |
| [C_raw__rejected](C_raw__rejected.rs) | 应当拒绝 | 8/8 |  |
| [C_raw_add](C_raw_add.rs) | 正常运行 | 6/6 |  |
| [C_raw_borrow](C_raw_borrow.rs) | 正常运行 | 7/7 |  |
| [C_raw_coerce](C_raw_coerce.rs) | 正常运行 | 5/5 |  |
| [C_raw_compare](C_raw_compare.rs) | 正常运行 | 5/5 |  |
| [C_target](C_target.rs) | 正常运行 | 3/3 |  |
| [C_target__ub](C_target__ub.rs) | 未定义行为 | 3/3 |  |

## D. 内部可变性

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [D_cell](D_cell.rs) | 正常运行 | 6/6 |  |
| [D_cell__rejected](D_cell__rejected.rs) | 应当拒绝 | 3/3 |  |
| [D_refcell](D_refcell.rs) | 正常运行 | 8/8 |  |
| [D_unsafe_cell](D_unsafe_cell.rs) | 正常运行 | 2/2 |  |
| [D_unsafe_cell__ub](D_unsafe_cell__ub.rs) | 未定义行为 | 3/3 |  |

## E. 未初始化的内存和手动管理的内存

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [E_alloc](E_alloc.rs) | 正常运行 | 4/4 |  |
| [E_alloc__ub](E_alloc__ub.rs) | 未定义行为 | 4/4 |  |
| [E_invalid__ub](E_invalid__ub.rs) | 未定义行为 | 3/3 |  |
| [E_manually_drop](E_manually_drop.rs) | 正常运行 | 3/3 |  |
| [E_maybe_uninit](E_maybe_uninit.rs) | 正常运行 | 3/3 |  |
| [E_mem](E_mem.rs) | 正常运行 | 4/4 |  |
| [E_owner_twice__ub](E_owner_twice__ub.rs) | 未定义行为 | 4/4 |  |
| [E_uninit__ub](E_uninit__ub.rs) | 未定义行为 | 4/4 |  |

## F. 会增长的容器

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [F_string](F_string.rs) | 正常运行 | 0/2 | 类型检查不接受（E0425: cannot find type `String` in this scope） |
| [F_vec](F_vec.rs) | 正常运行 | 7/7 |  |
| [F_vec__rejected](F_vec__rejected.rs) | 应当拒绝 | 4/4 |  |
| [F_vec__ub](F_vec__ub.rs) | 未定义行为 | 3/3 |  |

## G. drop

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [G_box_rc](G_box_rc.rs) | 正常运行 | 5/5 |  |
| [G_cell_log](G_cell_log.rs) | 正常运行 | 2/2 |  |
| [G_drop__rejected](G_drop__rejected.rs) | 应当拒绝 | 5/5 |  |
| [G_locals](G_locals.rs) | 正常运行 | 5/5 |  |
| [G_moves](G_moves.rs) | 正常运行 | 5/5 |  |
| [G_parts](G_parts.rs) | 正常运行 | 3/3 |  |
| [G_temporaries](G_temporaries.rs) | 正常运行 | 5/5 |  |
| [G_unwind](G_unwind.rs) | 正常运行 | 4/4 |  |

## H. 共享所有权

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [H_cycle](H_cycle.rs) | 正常运行 | 2/2 |  |
| [H_rc](H_rc.rs) | 正常运行 | 4/4 |  |
| [H_rc__rejected](H_rc__rejected.rs) | 应当拒绝 | 3/3 |  |
| [H_rc__ub](H_rc__ub.rs) | 未定义行为 | 3/3 |  |
| [H_rc_unique](H_rc_unique.rs) | 正常运行 | 3/3 |  |
| [H_weak](H_weak.rs) | 正常运行 | 3/3 |  |

## I. 借用检查

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [I_closure](I_closure.rs) | 正常运行 | 3/3 |  |
| [I_closure__rejected](I_closure__rejected.rs) | 应当拒绝 | 7/7 |  |
| [I_conflict__rejected](I_conflict__rejected.rs) | 应当拒绝 | 8/8 |  |
| [I_conflict_flow__rejected](I_conflict_flow__rejected.rs) | 应当拒绝 | 5/5 |  |
| [I_dangling__rejected](I_dangling__rejected.rs) | 应当拒绝 | 6/6 |  |
| [I_disjoint](I_disjoint.rs) | 正常运行 | 4/4 |  |
| [I_elision__rejected](I_elision__rejected.rs) | 应当拒绝 | 3/3 |  |
| [I_flow](I_flow.rs) | 正常运行 | 5/5 |  |
| [I_function__rejected](I_function__rejected.rs) | 应当拒绝 | 3/3 |  |
| [I_immutable__rejected](I_immutable__rejected.rs) | 应当拒绝 | 7/7 |  |
| [I_init](I_init.rs) | 正常运行 | 2/2 |  |
| [I_init__rejected](I_init__rejected.rs) | 应当拒绝 | 2/2 |  |
| [I_lifetime](I_lifetime.rs) | 正常运行 | 3/3 |  |
| [I_lifetime__rejected](I_lifetime__rejected.rs) | 应当拒绝 | 5/5 |  |
| [I_lifetime_struct](I_lifetime_struct.rs) | 正常运行 | 4/4 |  |
| [I_lifetime_struct__rejected](I_lifetime_struct__rejected.rs) | 应当拒绝 | 4/4 |  |
| [I_move__rejected](I_move__rejected.rs) | 应当拒绝 | 8/8 |  |
| [I_nll](I_nll.rs) | 正常运行 | 4/4 |  |
| [I_reborrow](I_reborrow.rs) | 正常运行 | 6/6 |  |
| [I_two_phase](I_two_phase.rs) | 正常运行 | 1/1 |  |

## J. unsafe 代码的别名规则（Tree Borrows）

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [J_cell](J_cell.rs) | 正常运行 | 3/3 |  |
| [J_cell__ub](J_cell__ub.rs) | 未定义行为 | 2/2 |  |
| [J_disjoint](J_disjoint.rs) | 正常运行 | 4/4 |  |
| [J_disjoint__ub](J_disjoint__ub.rs) | 未定义行为 | 2/2 |  |
| [J_moved](J_moved.rs) | 正常运行 | 9/9 |  |
| [J_moved__ub](J_moved__ub.rs) | 未定义行为 | 13/13 |  |
| [J_mutable](J_mutable.rs) | 正常运行 | 6/6 |  |
| [J_mutable__ub](J_mutable__ub.rs) | 未定义行为 | 5/5 |  |
| [J_parameter](J_parameter.rs) | 正常运行 | 4/4 |  |
| [J_parameter__ub](J_parameter__ub.rs) | 未定义行为 | 5/5 |  |
| [J_shared](J_shared.rs) | 正常运行 | 2/2 |  |
| [J_shared__ub](J_shared__ub.rs) | 未定义行为 | 3/3 |  |
