# 内存模型的测试结果

由 `python3 tests-lean/memory.py` 生成，不要手改。每个用例应有的结果由 rustc 1.94.0 和 Miri（Tree Borrows）确认，记在 [expected.json](expected.json) 里；再从同一份源码在 Lean 里运行。

| 种类 | 文件 | 用例 | 通过 | 通过的条件 |
| --- | --- | --- | --- | --- |
| 正常运行 | 246 | 2185 | 2185 | 返回值或 panic 的信息和 rustc 相同 |
| 未定义行为 | 104 | 576 | 576 | 运行时报告同一种未定义行为 |
| 应当拒绝 | 89 | 607 | 607 | 运行之前拒绝，错误码和 rustc 相同 |

## A. 静态内存

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [A_leak](A_leak.rs) | 正常运行 | 2/2 |  |
| [A_literal_bytes](A_literal_bytes.rs) | 正常运行 | 5/5 |  |
| [A_literal_copied](A_literal_copied.rs) | 正常运行 | 7/7 |  |
| [A_literal_elements](A_literal_elements.rs) | 正常运行 | 8/8 |  |
| [A_literal_mutable__ub](A_literal_mutable__ub.rs) | 未定义行为 | 4/4 |  |
| [A_literal_parts](A_literal_parts.rs) | 正常运行 | 4/4 |  |
| [A_promoted](A_promoted.rs) | 正常运行 | 8/8 |  |
| [A_static](A_static.rs) | 正常运行 | 5/5 |  |
| [A_static__rejected](A_static__rejected.rs) | 应当拒绝 | 5/5 |  |
| [A_static__ub](A_static__ub.rs) | 未定义行为 | 5/5 |  |
| [A_static_cells](A_static_cells.rs) | 正常运行 | 5/5 |  |
| [A_static_cells__ub](A_static_cells__ub.rs) | 未定义行为 | 2/2 |  |
| [A_static_local](A_static_local.rs) | 正常运行 | 1/1 |  |
| [A_static_mut](A_static_mut.rs) | 正常运行 | 2/2 |  |
| [A_static_mut_pointer](A_static_mut_pointer.rs) | 正常运行 | 3/3 |  |

## B. 切片

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [B_range](B_range.rs) | 正常运行 | 4/4 |  |
| [B_slice__rejected](B_slice__rejected.rs) | 应当拒绝 | 3/3 |  |
| [B_slice_align__ub](B_slice_align__ub.rs) | 未定义行为 | 4/4 |  |
| [B_slice_empty](B_slice_empty.rs) | 正常运行 | 4/4 |  |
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
| [C_empty_array](C_empty_array.rs) | 正常运行 | 4/4 |  |
| [C_empty_array__ub](C_empty_array__ub.rs) | 未定义行为 | 1/1 |  |
| [C_empty_box](C_empty_box.rs) | 正常运行 | 3/3 |  |
| [C_empty_box__ub](C_empty_box__ub.rs) | 未定义行为 | 1/1 |  |
| [C_empty_write](C_empty_write.rs) | 正常运行 | 3/3 |  |
| [C_empty_write_library](C_empty_write_library.rs) | 正常运行 | 6/6 |  |
| [C_free__ub](C_free__ub.rs) | 未定义行为 | 4/4 |  |
| [C_list](C_list.rs) | 正常运行 | 3/3 |  |
| [C_more_functions](C_more_functions.rs) | 正常运行 | 12/12 |  |
| [C_no_block__ub](C_no_block__ub.rs) | 未定义行为 | 3/3 |  |
| [C_no_storage](C_no_storage.rs) | 正常运行 | 14/14 |  |
| [C_no_storage__ub](C_no_storage__ub.rs) | 未定义行为 | 6/6 |  |
| [C_nonnull](C_nonnull.rs) | 正常运行 | 3/3 |  |
| [C_offset_zero](C_offset_zero.rs) | 正常运行 | 6/6 |  |
| [C_offset_zero__ub](C_offset_zero__ub.rs) | 未定义行为 | 2/2 |  |
| [C_ptr_functions](C_ptr_functions.rs) | 正常运行 | 5/5 |  |
| [C_raw__rejected](C_raw__rejected.rs) | 应当拒绝 | 8/8 |  |
| [C_raw_add](C_raw_add.rs) | 正常运行 | 6/6 |  |
| [C_raw_borrow](C_raw_borrow.rs) | 正常运行 | 7/7 |  |
| [C_raw_coerce](C_raw_coerce.rs) | 正常运行 | 7/7 |  |
| [C_raw_compare](C_raw_compare.rs) | 正常运行 | 5/5 |  |
| [C_second_drop__ub](C_second_drop__ub.rs) | 未定义行为 | 3/3 |  |
| [C_target](C_target.rs) | 正常运行 | 3/3 |  |
| [C_target__ub](C_target__ub.rs) | 未定义行为 | 3/3 |  |

## D. 内部可变性

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [D_atomic](D_atomic.rs) | 正常运行 | 10/10 |  |
| [D_cell](D_cell.rs) | 正常运行 | 6/6 |  |
| [D_cell__rejected](D_cell__rejected.rs) | 应当拒绝 | 3/3 |  |
| [D_cell_elements](D_cell_elements.rs) | 正常运行 | 3/3 |  |
| [D_cell_elements__ub](D_cell_elements__ub.rs) | 未定义行为 | 5/5 |  |
| [D_cell_empty](D_cell_empty.rs) | 正常运行 | 6/6 |  |
| [D_cell_empty__ub](D_cell_empty__ub.rs) | 未定义行为 | 1/1 |  |
| [D_cell_padding](D_cell_padding.rs) | 正常运行 | 1/1 |  |
| [D_cell_padding__ub](D_cell_padding__ub.rs) | 未定义行为 | 8/8 |  |
| [D_cell_swap](D_cell_swap.rs) | 正常运行 | 3/3 |  |
| [D_from_bytes](D_from_bytes.rs) | 正常运行 | 5/5 |  |
| [D_no_bytes](D_no_bytes.rs) | 正常运行 | 7/7 |  |
| [D_refcell](D_refcell.rs) | 正常运行 | 8/8 |  |
| [D_unsafe_cell](D_unsafe_cell.rs) | 正常运行 | 2/2 |  |
| [D_unsafe_cell__ub](D_unsafe_cell__ub.rs) | 未定义行为 | 3/3 |  |

## E. 未初始化的内存和手动管理的内存

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [E_alloc](E_alloc.rs) | 正常运行 | 4/4 |  |
| [E_alloc__ub](E_alloc__ub.rs) | 未定义行为 | 4/4 |  |
| [E_cell_arguments](E_cell_arguments.rs) | 正常运行 | 3/3 |  |
| [E_cell_arguments__ub](E_cell_arguments__ub.rs) | 未定义行为 | 12/12 |  |
| [E_guards_of_parts](E_guards_of_parts.rs) | 正常运行 | 15/15 |  |
| [E_guards_of_parts__ub](E_guards_of_parts__ub.rs) | 未定义行为 | 3/3 |  |
| [E_invalid__ub](E_invalid__ub.rs) | 未定义行为 | 3/3 |  |
| [E_manually_drop](E_manually_drop.rs) | 正常运行 | 3/3 |  |
| [E_manually_drop__ub](E_manually_drop__ub.rs) | 未定义行为 | 5/5 |  |
| [E_maybe_uninit](E_maybe_uninit.rs) | 正常运行 | 3/3 |  |
| [E_mem](E_mem.rs) | 正常运行 | 4/4 |  |
| [E_overloaded](E_overloaded.rs) | 正常运行 | 6/6 |  |
| [E_overloaded__ub](E_overloaded__ub.rs) | 未定义行为 | 8/8 |  |
| [E_overloaded_mixed](E_overloaded_mixed.rs) | 正常运行 | 15/15 |  |
| [E_overloaded_mixed__ub](E_overloaded_mixed__ub.rs) | 未定义行为 | 6/6 |  |
| [E_owner_twice__ub](E_owner_twice__ub.rs) | 未定义行为 | 4/4 |  |
| [E_reference_in_the_value__ub](E_reference_in_the_value__ub.rs) | 未定义行为 | 4/4 |  |
| [E_uninit__ub](E_uninit__ub.rs) | 未定义行为 | 4/4 |  |
| [E_uninit_without_values](E_uninit_without_values.rs) | 正常运行 | 1/1 |  |
| [E_zeroed_padding](E_zeroed_padding.rs) | 正常运行 | 3/3 |  |

## F. 会增长的容器

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [F_string](F_string.rs) | 正常运行 | 2/2 |  |
| [F_vec](F_vec.rs) | 正常运行 | 7/7 |  |
| [F_vec__rejected](F_vec__rejected.rs) | 应当拒绝 | 4/4 |  |
| [F_vec__ub](F_vec__ub.rs) | 未定义行为 | 3/3 |  |

## G. drop

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [G_blocks](G_blocks.rs) | 正常运行 | 14/14 |  |
| [G_blocks__ub](G_blocks__ub.rs) | 未定义行为 | 5/5 |  |
| [G_box_rc](G_box_rc.rs) | 正常运行 | 5/5 |  |
| [G_cell_log](G_cell_log.rs) | 正常运行 | 2/2 |  |
| [G_drop__rejected](G_drop__rejected.rs) | 应当拒绝 | 5/5 |  |
| [G_drop_function](G_drop_function.rs) | 正常运行 | 1/1 |  |
| [G_drop_function__ub](G_drop_function__ub.rs) | 未定义行为 | 2/2 |  |
| [G_drop_in_place_empty](G_drop_in_place_empty.rs) | 正常运行 | 1/1 |  |
| [G_drop_in_place_empty__ub](G_drop_in_place_empty__ub.rs) | 未定义行为 | 4/4 |  |
| [G_drop_of_the_rest](G_drop_of_the_rest.rs) | 正常运行 | 4/4 |  |
| [G_lent_drops](G_lent_drops.rs) | 正常运行 | 9/9 |  |
| [G_lent_drops__ub](G_lent_drops__ub.rs) | 未定义行为 | 10/10 |  |
| [G_library_drops](G_library_drops.rs) | 正常运行 | 6/6 |  |
| [G_locals](G_locals.rs) | 正常运行 | 5/5 |  |
| [G_make_mut_bytes](G_make_mut_bytes.rs) | 正常运行 | 3/3 |  |
| [G_make_mut_bytes__ub](G_make_mut_bytes__ub.rs) | 未定义行为 | 1/1 |  |
| [G_moves](G_moves.rs) | 正常运行 | 5/5 |  |
| [G_parts](G_parts.rs) | 正常运行 | 3/3 |  |
| [G_temporaries](G_temporaries.rs) | 正常运行 | 5/5 |  |
| [G_unwind](G_unwind.rs) | 正常运行 | 4/4 |  |
| [G_weak_block](G_weak_block.rs) | 正常运行 | 2/2 |  |
| [G_weak_block__ub](G_weak_block__ub.rs) | 未定义行为 | 1/1 |  |
| [G_weak_blocks](G_weak_blocks.rs) | 正常运行 | 8/8 |  |
| [G_weak_blocks__ub](G_weak_blocks__ub.rs) | 未定义行为 | 4/4 |  |

## H. 共享所有权

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [H_counters](H_counters.rs) | 正常运行 | 4/4 |  |
| [H_counters__ub](H_counters__ub.rs) | 未定义行为 | 10/10 |  |
| [H_cycle](H_cycle.rs) | 正常运行 | 2/2 |  |
| [H_rc](H_rc.rs) | 正常运行 | 4/4 |  |
| [H_rc__rejected](H_rc__rejected.rs) | 应当拒绝 | 3/3 |  |
| [H_rc__ub](H_rc__ub.rs) | 未定义行为 | 3/3 |  |
| [H_rc_unique](H_rc_unique.rs) | 正常运行 | 3/3 |  |
| [H_weak](H_weak.rs) | 正常运行 | 3/3 |  |
| [H_weak_twice](H_weak_twice.rs) | 正常运行 | 1/1 |  |
| [H_weak_twice__ub](H_weak_twice__ub.rs) | 未定义行为 | 2/2 |  |

## I. 借用检查

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [I_captured_from_drop](I_captured_from_drop.rs) | 正常运行 | 5/5 |  |
| [I_captured_parts](I_captured_parts.rs) | 正常运行 | 18/18 |  |
| [I_captured_parts__rejected](I_captured_parts__rejected.rs) | 应当拒绝 | 3/3 |  |
| [I_captured_places](I_captured_places.rs) | 正常运行 | 21/21 |  |
| [I_captured_sizes](I_captured_sizes.rs) | 正常运行 | 12/12 |  |
| [I_captures](I_captures.rs) | 正常运行 | 5/5 |  |
| [I_captures__rejected](I_captures__rejected.rs) | 应当拒绝 | 1/1 |  |
| [I_closure](I_closure.rs) | 正常运行 | 3/3 |  |
| [I_closure__rejected](I_closure__rejected.rs) | 应当拒绝 | 7/7 |  |
| [I_closures_passed_on](I_closures_passed_on.rs) | 正常运行 | 16/16 |  |
| [I_closures_passed_on__rejected](I_closures_passed_on__rejected.rs) | 应当拒绝 | 5/5 |  |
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
| [I_partly_written_capture](I_partly_written_capture.rs) | 正常运行 | 10/10 |  |
| [I_raw_in_fn_closure](I_raw_in_fn_closure.rs) | 正常运行 | 3/3 |  |
| [I_raw_in_fn_closure__rejected](I_raw_in_fn_closure__rejected.rs) | 应当拒绝 | 2/2 |  |
| [I_reborrow](I_reborrow.rs) | 正常运行 | 6/6 |  |
| [I_reference_in_struct](I_reference_in_struct.rs) | 正常运行 | 5/5 |  |
| [I_reference_in_struct__rejected](I_reference_in_struct__rejected.rs) | 应当拒绝 | 6/6 |  |
| [I_two_phase](I_two_phase.rs) | 正常运行 | 1/1 |  |

## J. unsafe 代码的别名规则（Tree Borrows）

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [J_cell](J_cell.rs) | 正常运行 | 3/3 |  |
| [J_cell__ub](J_cell__ub.rs) | 未定义行为 | 2/2 |  |
| [J_disjoint](J_disjoint.rs) | 正常运行 | 4/4 |  |
| [J_disjoint__ub](J_disjoint__ub.rs) | 未定义行为 | 2/2 |  |
| [J_empty_field](J_empty_field.rs) | 正常运行 | 3/3 |  |
| [J_enum_ranges](J_enum_ranges.rs) | 正常运行 | 5/5 |  |
| [J_moved](J_moved.rs) | 正常运行 | 9/9 |  |
| [J_moved__ub](J_moved__ub.rs) | 未定义行为 | 13/13 |  |
| [J_mutable](J_mutable.rs) | 正常运行 | 6/6 |  |
| [J_mutable__ub](J_mutable__ub.rs) | 未定义行为 | 5/5 |  |
| [J_no_bytes](J_no_bytes.rs) | 正常运行 | 7/7 |  |
| [J_parameter](J_parameter.rs) | 正常运行 | 4/4 |  |
| [J_parameter__ub](J_parameter__ub.rs) | 未定义行为 | 5/5 |  |
| [J_shared](J_shared.rs) | 正常运行 | 2/2 |  |
| [J_shared__ub](J_shared__ub.rs) | 未定义行为 | 3/3 |  |
| [J_shared_tags](J_shared_tags.rs) | 正常运行 | 3/3 |  |
| [J_written__ub](J_written__ub.rs) | 未定义行为 | 4/4 |  |

## K. 类型推断和标准库

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [K_coercion](K_coercion.rs) | 正常运行 | 16/16 |  |
| [K_generic](K_generic.rs) | 正常运行 | 8/8 |  |
| [K_inference](K_inference.rs) | 正常运行 | 10/10 |  |
| [K_library](K_library.rs) | 正常运行 | 17/17 |  |
| [K_method](K_method.rs) | 正常运行 | 10/10 |  |
| [K_names](K_names.rs) | 正常运行 | 6/6 |  |
| [K_types__rejected](K_types__rejected.rs) | 应当拒绝 | 64/64 |  |

## L. 循环、迭代器、赋值、闭包、字符串、`ref` 模式、部分移动和函数体里的项

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [L_arc](L_arc.rs) | 正常运行 | 10/10 |  |
| [L_assign](L_assign.rs) | 正常运行 | 9/9 |  |
| [L_assoc_consts](L_assoc_consts.rs) | 正常运行 | 12/12 |  |
| [L_assoc_consts__rejected](L_assoc_consts__rejected.rs) | 应当拒绝 | 11/11 |  |
| [L_assoc_consts__ub](L_assoc_consts__ub.rs) | 未定义行为 | 3/3 |  |
| [L_assoc_consts_borrows__rejected](L_assoc_consts_borrows__rejected.rs) | 应当拒绝 | 3/3 |  |
| [L_attributes](L_attributes.rs) | 正常运行 | 4/4 |  |
| [L_attributes__rejected](L_attributes__rejected.rs) | 应当拒绝 | 4/4 |  |
| [L_callable](L_callable.rs) | 正常运行 | 8/8 |  |
| [L_callable__rejected](L_callable__rejected.rs) | 应当拒绝 | 7/7 |  |
| [L_callable_reference](L_callable_reference.rs) | 正常运行 | 7/7 |  |
| [L_callable_reference__rejected](L_callable_reference__rejected.rs) | 应当拒绝 | 4/4 |  |
| [L_checked_conversions](L_checked_conversions.rs) | 正常运行 | 10/10 |  |
| [L_closure_modes__rejected](L_closure_modes__rejected.rs) | 应当拒绝 | 4/4 |  |
| [L_closure_results](L_closure_results.rs) | 正常运行 | 7/7 |  |
| [L_closure_results__rejected](L_closure_results__rejected.rs) | 应当拒绝 | 8/8 |  |
| [L_closure_types](L_closure_types.rs) | 正常运行 | 13/13 |  |
| [L_closure_types__rejected](L_closure_types__rejected.rs) | 应当拒绝 | 6/6 |  |
| [L_conventions](L_conventions.rs) | 正常运行 | 5/5 |  |
| [L_conventions__rejected](L_conventions__rejected.rs) | 应当拒绝 | 6/6 |  |
| [L_conventions__ub](L_conventions__ub.rs) | 未定义行为 | 3/3 |  |
| [L_conversions](L_conversions.rs) | 正常运行 | 10/10 |  |
| [L_copy_impls](L_copy_impls.rs) | 正常运行 | 4/4 |  |
| [L_deref](L_deref.rs) | 正常运行 | 9/9 |  |
| [L_deref__rejected](L_deref__rejected.rs) | 应当拒绝 | 9/9 |  |
| [L_dyn_callables](L_dyn_callables.rs) | 正常运行 | 15/15 |  |
| [L_dyn_callables__rejected](L_dyn_callables__rejected.rs) | 应当拒绝 | 11/11 |  |
| [L_dyn_callables_types__rejected](L_dyn_callables_types__rejected.rs) | 应当拒绝 | 5/5 |  |
| [L_equality](L_equality.rs) | 正常运行 | 12/12 |  |
| [L_equality__rejected](L_equality__rejected.rs) | 应当拒绝 | 12/12 |  |
| [L_equality__ub](L_equality__ub.rs) | 未定义行为 | 4/4 |  |
| [L_equality_borrows__rejected](L_equality_borrows__rejected.rs) | 应当拒绝 | 2/2 |  |
| [L_for](L_for.rs) | 正常运行 | 18/18 |  |
| [L_for__rejected](L_for__rejected.rs) | 应当拒绝 | 19/19 |  |
| [L_for__ub](L_for__ub.rs) | 未定义行为 | 3/3 |  |
| [L_from](L_from.rs) | 正常运行 | 23/23 |  |
| [L_from__rejected](L_from__rejected.rs) | 应当拒绝 | 8/8 |  |
| [L_from_borrows__rejected](L_from_borrows__rejected.rs) | 应当拒绝 | 4/4 |  |
| [L_impl_methods__rejected](L_impl_methods__rejected.rs) | 应当拒绝 | 1/1 |  |
| [L_impl_parameters](L_impl_parameters.rs) | 正常运行 | 11/11 |  |
| [L_impl_parameters__rejected](L_impl_parameters__rejected.rs) | 应当拒绝 | 6/6 |  |
| [L_impl_parameters_borrows__rejected](L_impl_parameters_borrows__rejected.rs) | 应当拒绝 | 4/4 |  |
| [L_items](L_items.rs) | 正常运行 | 15/15 |  |
| [L_items__rejected](L_items__rejected.rs) | 应当拒绝 | 5/5 |  |
| [L_items_borrows__rejected](L_items_borrows__rejected.rs) | 应当拒绝 | 4/4 |  |
| [L_items_names](L_items_names.rs) | 正常运行 | 14/14 |  |
| [L_items_types__rejected](L_items_types__rejected.rs) | 应当拒绝 | 3/3 |  |
| [L_iterator](L_iterator.rs) | 正常运行 | 12/12 |  |
| [L_iterator__rejected](L_iterator__rejected.rs) | 应当拒绝 | 4/4 |  |
| [L_iterator__ub](L_iterator__ub.rs) | 未定义行为 | 3/3 |  |
| [L_iterator_borrows__rejected](L_iterator_borrows__rejected.rs) | 应当拒绝 | 6/6 |  |
| [L_iterator_references](L_iterator_references.rs) | 正常运行 | 6/6 |  |
| [L_iterator_references__rejected](L_iterator_references__rejected.rs) | 应当拒绝 | 3/3 |  |
| [L_iterators](L_iterators.rs) | 正常运行 | 34/34 |  |
| [L_iterators__rejected](L_iterators__rejected.rs) | 应当拒绝 | 14/14 |  |
| [L_iterators_borrows__rejected](L_iterators_borrows__rejected.rs) | 应当拒绝 | 11/11 |  |
| [L_library__rejected](L_library__rejected.rs) | 应当拒绝 | 8/8 |  |
| [L_library__ub](L_library__ub.rs) | 未定义行为 | 4/4 |  |
| [L_library_borrows__rejected](L_library_borrows__rejected.rs) | 应当拒绝 | 5/5 |  |
| [L_library_values](L_library_values.rs) | 正常运行 | 15/15 |  |
| [L_library_values__rejected](L_library_values__rejected.rs) | 应当拒绝 | 3/3 |  |
| [L_library_values__ub](L_library_values__ub.rs) | 未定义行为 | 3/3 |  |
| [L_library_values_borrows__rejected](L_library_values_borrows__rejected.rs) | 应当拒绝 | 3/3 |  |
| [L_maybe_unsized](L_maybe_unsized.rs) | 正常运行 | 17/17 |  |
| [L_maybe_unsized__rejected](L_maybe_unsized__rejected.rs) | 应当拒绝 | 5/5 |  |
| [L_order](L_order.rs) | 正常运行 | 6/6 |  |
| [L_order__rejected](L_order__rejected.rs) | 应当拒绝 | 5/5 |  |
| [L_partial_moves](L_partial_moves.rs) | 正常运行 | 9/9 |  |
| [L_partial_moves__rejected](L_partial_moves__rejected.rs) | 应当拒绝 | 6/6 |  |
| [L_pin](L_pin.rs) | 正常运行 | 15/15 |  |
| [L_pin__rejected](L_pin__rejected.rs) | 应当拒绝 | 5/5 |  |
| [L_pin_borrows__rejected](L_pin_borrows__rejected.rs) | 应当拒绝 | 12/12 |  |
| [L_ranges](L_ranges.rs) | 正常运行 | 15/15 |  |
| [L_ranges__rejected](L_ranges__rejected.rs) | 应当拒绝 | 3/3 |  |
| [L_ranges__ub](L_ranges__ub.rs) | 未定义行为 | 2/2 |  |
| [L_ranges_borrows__rejected](L_ranges_borrows__rejected.rs) | 应当拒绝 | 7/7 |  |
| [L_raw_owners](L_raw_owners.rs) | 正常运行 | 10/10 |  |
| [L_raw_owners__ub](L_raw_owners__ub.rs) | 未定义行为 | 9/9 |  |
| [L_ref_patterns](L_ref_patterns.rs) | 正常运行 | 20/20 |  |
| [L_ref_patterns__rejected](L_ref_patterns__rejected.rs) | 应当拒绝 | 5/5 |  |
| [L_ref_patterns__ub](L_ref_patterns__ub.rs) | 未定义行为 | 4/4 |  |
| [L_ref_patterns_borrows__rejected](L_ref_patterns_borrows__rejected.rs) | 应当拒绝 | 9/9 |  |
| [L_ref_patterns_names__rejected](L_ref_patterns_names__rejected.rs) | 应当拒绝 | 2/2 |  |
| [L_retyped_blocks](L_retyped_blocks.rs) | 正常运行 | 12/12 |  |
| [L_retyped_blocks__ub](L_retyped_blocks__ub.rs) | 未定义行为 | 1/1 |  |
| [L_slices_of_cells](L_slices_of_cells.rs) | 正常运行 | 10/10 |  |
| [L_slices_of_cells__ub](L_slices_of_cells__ub.rs) | 未定义行为 | 1/1 |  |
| [L_sorting](L_sorting.rs) | 正常运行 | 10/10 |  |
| [L_string](L_string.rs) | 正常运行 | 8/8 |  |
| [L_string__rejected](L_string__rejected.rs) | 应当拒绝 | 7/7 |  |
| [L_try](L_try.rs) | 正常运行 | 10/10 |  |
| [L_try__rejected](L_try__rejected.rs) | 应当拒绝 | 6/6 |  |
| [L_try_borrows__rejected](L_try_borrows__rejected.rs) | 应当拒绝 | 2/2 |  |
| [L_try_types](L_try_types.rs) | 正常运行 | 6/6 |  |
| [L_unsized](L_unsized.rs) | 正常运行 | 7/7 |  |
| [L_unsized__rejected](L_unsized__rejected.rs) | 应当拒绝 | 4/4 |  |
| [L_update](L_update.rs) | 正常运行 | 5/5 |  |
| [L_update__rejected](L_update__rejected.rs) | 应当拒绝 | 6/6 |  |
| [L_vec_copies](L_vec_copies.rs) | 正常运行 | 7/7 |  |
| [L_vec_copies__ub](L_vec_copies__ub.rs) | 未定义行为 | 1/1 |  |

## M. 字节和布局

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [M_bytes](M_bytes.rs) | 正常运行 | 51/51 |  |
| [M_bytes__ub](M_bytes__ub.rs) | 未定义行为 | 22/22 |  |
| [M_bytes_after_a_move](M_bytes_after_a_move.rs) | 正常运行 | 10/10 |  |
| [M_bytes_container](M_bytes_container.rs) | 正常运行 | 7/7 |  |
| [M_enum_bytes](M_enum_bytes.rs) | 正常运行 | 5/5 |  |
| [M_enum_moved](M_enum_moved.rs) | 正常运行 | 15/15 |  |
| [M_enum_moved__ub](M_enum_moved__ub.rs) | 未定义行为 | 3/3 |  |
| [M_enum_numbers](M_enum_numbers.rs) | 正常运行 | 3/3 |  |
| [M_enum_other_variant](M_enum_other_variant.rs) | 正常运行 | 4/4 |  |
| [M_enum_part](M_enum_part.rs) | 正常运行 | 5/5 |  |
| [M_enum_part__ub](M_enum_part__ub.rs) | 未定义行为 | 3/3 |  |
| [M_enum_references](M_enum_references.rs) | 正常运行 | 13/13 |  |
| [M_enum_references__ub](M_enum_references__ub.rs) | 未定义行为 | 2/2 |  |
| [M_enum_tag__ub](M_enum_tag__ub.rs) | 未定义行为 | 6/6 |  |
| [M_enum_turned](M_enum_turned.rs) | 正常运行 | 1/1 |  |
| [M_enum_turned__ub](M_enum_turned__ub.rs) | 未定义行为 | 2/2 |  |
| [M_enum_uninit](M_enum_uninit.rs) | 正常运行 | 6/6 |  |
| [M_fat_pointer](M_fat_pointer.rs) | 正常运行 | 5/5 |  |
| [M_int_bytes](M_int_bytes.rs) | 正常运行 | 27/27 |  |
| [M_layout](M_layout.rs) | 正常运行 | 47/47 |  |
| [M_layout_constant](M_layout_constant.rs) | 正常运行 | 2/2 |  |
| [M_layout_enum](M_layout_enum.rs) | 正常运行 | 45/45 |  |
| [M_layout_length](M_layout_length.rs) | 正常运行 | 2/2 |  |
| [M_layout_offset](M_layout_offset.rs) | 正常运行 | 14/14 |  |
| [M_layout_repr](M_layout_repr.rs) | 正常运行 | 22/22 |  |
| [M_layout_repr_enum](M_layout_repr_enum.rs) | 正常运行 | 13/13 |  |
| [M_layout_union](M_layout_union.rs) | 正常运行 | 8/8 |  |
| [M_layout_used_niche](M_layout_used_niche.rs) | 正常运行 | 5/5 |  |
| [M_lengths](M_lengths.rs) | 正常运行 | 15/15 |  |
| [M_lengths__rejected](M_lengths__rejected.rs) | 应当拒绝 | 3/3 |  |
| [M_lengths_constants__rejected](M_lengths_constants__rejected.rs) | 应当拒绝 | 1/1 |  |
| [M_lengths_cycle__rejected](M_lengths_cycle__rejected.rs) | 应当拒绝 | 3/3 |  |
| [M_lengths_values__rejected](M_lengths_values__rejected.rs) | 应当拒绝 | 4/4 |  |
| [M_padding_swap](M_padding_swap.rs) | 正常运行 | 4/4 |  |
| [M_padding_union__ub](M_padding_union__ub.rs) | 未定义行为 | 2/2 |  |
| [M_padding_view](M_padding_view.rs) | 正常运行 | 4/4 |  |
| [M_parts_after_a_move](M_parts_after_a_move.rs) | 正常运行 | 9/9 |  |
| [M_swap_padding](M_swap_padding.rs) | 正常运行 | 3/3 |  |
| [M_swap_padding__ub](M_swap_padding__ub.rs) | 未定义行为 | 1/1 |  |
| [M_transmute](M_transmute.rs) | 正常运行 | 35/35 |  |
| [M_transmute__ub](M_transmute__ub.rs) | 未定义行为 | 16/16 |  |
| [M_written_after_a_move](M_written_after_a_move.rs) | 正常运行 | 6/6 |  |

## N. 数值地址

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [N_address](N_address.rs) | 正常运行 | 41/41 |  |
| [N_address__ub](N_address__ub.rs) | 未定义行为 | 20/20 |  |
| [N_byte_of_pointer](N_byte_of_pointer.rs) | 正常运行 | 9/9 |  |
| [N_empty_reference](N_empty_reference.rs) | 正常运行 | 2/2 |  |
| [N_empty_reference__ub](N_empty_reference__ub.rs) | 未定义行为 | 1/1 |  |
| [N_exposed_tags](N_exposed_tags.rs) | 正常运行 | 3/3 |  |
| [N_nothing](N_nothing.rs) | 正常运行 | 6/6 |  |
| [N_nothing__ub](N_nothing__ub.rs) | 未定义行为 | 1/1 |  |
| [N_number_arithmetic__ub](N_number_arithmetic__ub.rs) | 未定义行为 | 3/3 |  |
| [N_number_end__ub](N_number_end__ub.rs) | 未定义行为 | 6/6 |  |
| [N_number_ends__ub](N_number_ends__ub.rs) | 未定义行为 | 6/6 |  |
| [N_number_parent](N_number_parent.rs) | 正常运行 | 3/3 |  |
| [N_number_parent__ub](N_number_parent__ub.rs) | 未定义行为 | 1/1 |  |
| [N_number_references](N_number_references.rs) | 正常运行 | 9/9 |  |
| [N_number_references__ub](N_number_references__ub.rs) | 未定义行为 | 6/6 |  |
| [N_number_wrapping__ub](N_number_wrapping__ub.rs) | 未定义行为 | 2/2 |  |
| [N_numbers_moved](N_numbers_moved.rs) | 正常运行 | 11/11 |  |
| [N_numbers_moved__ub](N_numbers_moved__ub.rs) | 未定义行为 | 4/4 |  |
| [N_places](N_places.rs) | 正常运行 | 17/17 |  |
| [N_places__ub](N_places__ub.rs) | 未定义行为 | 16/16 |  |
| [N_wrapping_offsets](N_wrapping_offsets.rs) | 正常运行 | 6/6 |  |

## O. 用 union 换类型

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [O_union](O_union.rs) | 正常运行 | 30/30 |  |
| [O_union__ub](O_union__ub.rs) | 未定义行为 | 13/13 |  |

## P. 分配和释放

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [P_alloc](P_alloc.rs) | 正常运行 | 21/21 |  |
| [P_alloc__ub](P_alloc__ub.rs) | 未定义行为 | 15/15 |  |
| [P_containers](P_containers.rs) | 正常运行 | 10/10 |  |
| [P_equal_array_pointers](P_equal_array_pointers.rs) | 正常运行 | 5/5 |  |
| [P_more_preconditions__ub](P_more_preconditions__ub.rs) | 未定义行为 | 9/9 |  |
| [P_null_non_null__ub](P_null_non_null__ub.rs) | 未定义行为 | 6/6 |  |
| [P_preconditions__ub](P_preconditions__ub.rs) | 未定义行为 | 2/2 |  |

## Q. 裸指针的函数

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [Q_align_to](Q_align_to.rs) | 正常运行 | 6/6 |  |
| [Q_array_functions](Q_array_functions.rs) | 正常运行 | 6/6 |  |
| [Q_call_of_no_function__ub](Q_call_of_no_function__ub.rs) | 未定义行为 | 2/2 |  |
| [Q_cast_functions](Q_cast_functions.rs) | 正常运行 | 13/13 |  |
| [Q_cast_functions__ub](Q_cast_functions__ub.rs) | 未定义行为 | 16/16 |  |
| [Q_cast_of_no_function](Q_cast_of_no_function.rs) | 正常运行 | 1/1 |  |
| [Q_cast_of_no_function__ub](Q_cast_of_no_function__ub.rs) | 未定义行为 | 4/4 |  |
| [Q_chunks](Q_chunks.rs) | 正常运行 | 16/16 |  |
| [Q_chunks__ub](Q_chunks__ub.rs) | 未定义行为 | 7/7 |  |
| [Q_functions](Q_functions.rs) | 正常运行 | 43/43 |  |
| [Q_functions_not_called](Q_functions_not_called.rs) | 正常运行 | 2/2 |  |
| [Q_functions_not_called__ub](Q_functions_not_called__ub.rs) | 未定义行为 | 1/1 |  |
| [Q_library](Q_library.rs) | 正常运行 | 28/28 |  |
| [Q_nonnull](Q_nonnull.rs) | 正常运行 | 11/11 |  |
| [Q_order__ub](Q_order__ub.rs) | 未定义行为 | 5/5 |  |
| [Q_order_access__ub](Q_order_access__ub.rs) | 未定义行为 | 22/22 |  |
| [Q_order_fields__ub](Q_order_fields__ub.rs) | 未定义行为 | 1/1 |  |
| [Q_pointer_api](Q_pointer_api.rs) | 正常运行 | 41/41 |  |
| [Q_pointer_api__ub](Q_pointer_api__ub.rs) | 未定义行为 | 21/21 |  |
| [Q_slices_and_vectors](Q_slices_and_vectors.rs) | 正常运行 | 19/19 |  |
| [Q_slices_and_vectors__ub](Q_slices_and_vectors__ub.rs) | 未定义行为 | 4/4 |  |
| [Q_swap_references](Q_swap_references.rs) | 正常运行 | 3/3 |  |
| [Q_swap_references__ub](Q_swap_references__ub.rs) | 未定义行为 | 14/14 |  |
| [Q_text](Q_text.rs) | 正常运行 | 14/14 |  |

## R. 对齐

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [R_align](R_align.rs) | 正常运行 | 21/21 |  |
| [R_align__ub](R_align__ub.rs) | 未定义行为 | 18/18 |  |
| [R_empty_copy](R_empty_copy.rs) | 正常运行 | 2/2 |  |
| [R_empty_copy__ub](R_empty_copy__ub.rs) | 未定义行为 | 4/4 |  |

## S. 用 unsafe 写的数据结构和惯用法

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [S_blocks](S_blocks.rs) | 正常运行 | 7/7 |  |
| [S_blocks__ub](S_blocks__ub.rs) | 未定义行为 | 2/2 |  |
| [S_callback](S_callback.rs) | 正常运行 | 4/4 |  |
| [S_cells](S_cells.rs) | 正常运行 | 7/7 |  |
| [S_containers](S_containers.rs) | 正常运行 | 13/13 |  |
| [S_erased](S_erased.rs) | 正常运行 | 2/2 |  |
| [S_erased_bytes](S_erased_bytes.rs) | 正常运行 | 14/14 |  |
| [S_erased_closures](S_erased_closures.rs) | 正常运行 | 5/5 |  |
| [S_idioms](S_idioms.rs) | 正常运行 | 12/12 |  |
| [S_idioms__ub](S_idioms__ub.rs) | 未定义行为 | 9/9 |  |
| [S_lists](S_lists.rs) | 正常运行 | 7/7 |  |
| [S_low](S_low.rs) | 正常运行 | 11/11 |  |
| [S_low__ub](S_low__ub.rs) | 未定义行为 | 2/2 |  |
| [S_more_programs](S_more_programs.rs) | 正常运行 | 12/12 |  |
| [S_moved](S_moved.rs) | 正常运行 | 6/6 |  |
| [S_nomicon_vec](S_nomicon_vec.rs) | 正常运行 | 4/4 |  |
| [S_out_pointer](S_out_pointer.rs) | 正常运行 | 3/3 |  |
| [S_own_rc](S_own_rc.rs) | 正常运行 | 3/3 |  |
| [S_own_types](S_own_types.rs) | 正常运行 | 5/5 |  |
| [S_owners](S_owners.rs) | 正常运行 | 7/7 |  |
| [S_owners__ub](S_owners__ub.rs) | 未定义行为 | 1/1 |  |
| [S_programs](S_programs.rs) | 正常运行 | 9/9 |  |
| [S_small_vector](S_small_vector.rs) | 正常运行 | 2/2 |  |
| [S_small_vector_union](S_small_vector_union.rs) | 正常运行 | 3/3 |  |
| [S_structures](S_structures.rs) | 正常运行 | 10/10 |  |
| [S_unsafe](S_unsafe.rs) | 正常运行 | 13/13 |  |
| [S_vtables](S_vtables.rs) | 正常运行 | 8/8 |  |

## T. 别名规则：字节和换过类型的指针

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [T_alias](T_alias.rs) | 正常运行 | 29/29 |  |
| [T_alias__ub](T_alias__ub.rs) | 未定义行为 | 28/28 |  |

## V. 联合体（union）

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [V_more_functions](V_more_functions.rs) | 正常运行 | 16/16 |  |
| [V_resize_capacity](V_resize_capacity.rs) | 正常运行 | 2/2 |  |
| [V_resize_capacity__ub](V_resize_capacity__ub.rs) | 未定义行为 | 1/1 |  |
| [V_union](V_union.rs) | 正常运行 | 26/26 |  |
| [V_union_borrow__rejected](V_union_borrow__rejected.rs) | 应当拒绝 | 20/20 |  |
| [V_union_fields](V_union_fields.rs) | 正常运行 | 8/8 |  |
| [V_union_types__rejected](V_union_types__rejected.rs) | 应当拒绝 | 12/12 |  |
| [V_union_unsafe__rejected](V_union_unsafe__rejected.rs) | 应当拒绝 | 17/17 |  |

## W. 布局属性、判别值、函数指针、取地址的宏、unsafe trait

| 文件 | 种类 | 通过 | 没有通过的用例和原因 |
| --- | --- | --- | --- |
| [W_addr_of](W_addr_of.rs) | 正常运行 | 7/7 |  |
| [W_addr_of__rejected](W_addr_of__rejected.rs) | 应当拒绝 | 12/12 |  |
| [W_const_block](W_const_block.rs) | 正常运行 | 4/4 |  |
| [W_const_block__rejected](W_const_block__rejected.rs) | 应当拒绝 | 2/2 |  |
| [W_const_generic](W_const_generic.rs) | 正常运行 | 10/10 |  |
| [W_const_generic__rejected](W_const_generic__rejected.rs) | 应当拒绝 | 10/10 |  |
| [W_discriminant](W_discriminant.rs) | 正常运行 | 20/20 |  |
| [W_discriminant__rejected](W_discriminant__rejected.rs) | 应当拒绝 | 5/5 |  |
| [W_discriminant_cast__rejected](W_discriminant_cast__rejected.rs) | 应当拒绝 | 4/4 |  |
| [W_fn_pointer](W_fn_pointer.rs) | 正常运行 | 21/21 |  |
| [W_fn_pointer__rejected](W_fn_pointer__rejected.rs) | 应当拒绝 | 24/24 |  |
| [W_fn_pointer_unsafe](W_fn_pointer_unsafe.rs) | 正常运行 | 6/6 |  |
| [W_packed__rejected](W_packed__rejected.rs) | 应当拒绝 | 17/17 |  |
| [W_repr](W_repr.rs) | 正常运行 | 14/14 |  |
| [W_repr__rejected](W_repr__rejected.rs) | 应当拒绝 | 6/6 |  |
| [W_repr_place__rejected](W_repr_place__rejected.rs) | 应当拒绝 | 2/2 |  |
| [W_unsafe_method__rejected](W_unsafe_method__rejected.rs) | 应当拒绝 | 2/2 |  |
| [W_unsafe_trait](W_unsafe_trait.rs) | 正常运行 | 3/3 |  |
| [W_unsafe_trait__rejected](W_unsafe_trait__rejected.rs) | 应当拒绝 | 6/6 |  |
