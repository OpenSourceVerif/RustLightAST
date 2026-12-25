# 覆盖表各特性的测试结果

由 `python3 tests-lean/coverage.py` 生成，不要手改。特性的编号和名字来自覆盖表（Coverage-New）。

212 个特性，313 个 Rust 源文件，519 个用例。每个用例先由 rustc 1.94.0 运行，再从同一份源码经前端和检查在 Lean 里运行。

| 通过 | 特性数 | 含义 |
| --- | --- | --- |
| 全部 | 120 | 所有用例和 rustc 一致 |
| 部分 | 42 | 有的用例一致，有的没有通过 |
| 无 | 50 | 没有一致的用例 |

“一致”指返回值相同，或 panic 的原因相同。rustc 应当拒绝的程序，Lean 在检查时拒绝或运行时卡住都算一致。一个源文件里只要有一处不能解析，整个文件的用例都不能运行，所以能支持的部分和不能支持的部分放在不同的文件里。

## Types

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 1 | [Primitive / Integer](001_integer.rs) | 全部 | 3/3 |  |
| 2 | [Primitive / Bool](002_bool.rs) | 全部 | 2/2 |  |
| 3 | [Primitive / Char](003_char.rs) | 无 | 0/3 | `ascii`, `unicode`, `compare`：类型检查不接受 |
| 4 | [Primitive / Float](004_float.rs) | 无 | 0/3 | `f64`, `f32`, `nan`：不能解析 |
| 5 | [Primitive / Unit](005_unit.rs) | 全部 | 2/2 |  |
| 6 | [Primitive / Never](006_never.rs) | 全部 | 3/3 |  |
| 7 | [Compound / Tuple](007_tuple.rs) | 全部 | 3/3 |  |
| 8 | [Compound / Array](008_array.rs) | 全部 | 4/4 |  |
| 9 | [Compound / Slice](009_slice.rs) | 全部 | 5/5 |  |
| 10 | [Compound / str](010_str.rs) | 部分 | 3/4 | `equal`：类型检查不接受 |
| 11 | [Compound / Struct](011_struct.rs) | 全部 | 4/4 |  |
| 12 | [Compound / Enum](012_enum.rs) | 部分 | 2/3 | discriminants：不能解析 |
| 13 | [Compound / Union](013_union.rs) | 无 | 0/1 | `read_as_bytes`：不能解析 |
| 14 | [Reference & Pointer / Shared Reference](014_shared_reference.rs) | 全部 | 3/3 |  |
| 15 | [Reference & Pointer / Mutable Reference](015_mutable_reference.rs) | 全部 | 3/3 |  |
| 16 | [Reference & Pointer / Raw Pointer](016_raw_pointer.rs) | 全部 | 2/2 |  |
| 17 | [Function / Function Item](017_function_item.rs) | 全部 | 2/2 |  |
| 18 | [Function / Function Pointer](018_function_pointer.rs) | 无 | 0/3 | `choose`：不能解析；type of a variable：不能解析 |
| 19 | [Trait Object / dyn Trait](019_dyn_trait.rs) | 部分 | 1/4 | a trait of the program：不能解析 |
| 20 | [Trait Object / impl Trait](020_impl_trait.rs) | 无 | 0/2 | `argument`, `result`：不能解析 |
| 21 | [Conversion / Cast](021_cast.rs) | 部分 | 4/7 | characters：类型检查不接受；floats：不能解析 |
| 22 | [Conversion / Unsizing Coercion](022_unsizing.rs) | 部分 | 2/4 | boxes and other traits：不能解析 |
| 23 | [Conversion / Pointer Weakening](023_pointer_weakening.rs) | 全部 | 3/3 |  |
| 24 | [Conversion / Deref Coercion](024_deref_coercion.rs) | 部分 | 3/4 | `string`：类型检查不接受 |

## Expressions & Operations

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 25 | [Literal / Integer & Float](025_integer_float_literal.rs) | 部分 | 4/5 | floats：不能解析 |
| 26 | [Literal / Char & String](026_char_string_literal.rs) | 部分 | 4/5 | `char`：类型检查不接受 |
| 27 | [Operator / Arithmetic](027_arithmetic.rs) | 全部 | 3/3 |  |
| 28 | [Operator / Bitwise & Shift](028_bitwise_shift.rs) | 全部 | 5/5 |  |
| 29 | [Operator / Comparison](029_comparison.rs) | 全部 | 3/3 |  |
| 30 | [Operator / Logical](030_logical.rs) | 全部 | 4/4 |  |
| 31 | [Operator / Integer Overflow](031_integer_overflow.rs) | 部分 | 4/6 | methods that say what happens：类型检查不接受 |
| 32 | [Place / Variable](032_variable.rs) | 全部 | 1/1 |  |
| 33 | [Place / Field Access](033_field_access.rs) | 全部 | 3/3 |  |
| 34 | [Place / Index](034_index.rs) | 全部 | 5/5 |  |
| 35 | [Place / Dereference](035_dereference.rs) | 全部 | 3/3 |  |
| 36 | [Assignment / Assignment](036_assignment.rs) | 全部 | 4/4 |  |
| 37 | [Assignment / Compound Assignment](037_compound_assignment.rs) | 全部 | 2/2 |  |
| 38 | [Construction / Struct](038_struct_construction.rs) | 部分 | 3/4 | functional update：不能解析 |
| 39 | [Construction / Tuple](039_tuple_construction.rs) | 全部 | 2/2 |  |
| 40 | [Construction / Array](040_array_construction.rs) | 全部 | 2/2 |  |
| 41 | [Construction / Enum Variant](041_enum_construction.rs) | 全部 | 3/3 |  |
| 42 | [Range / Range](042_range.rs) | 部分 | 2/3 | `fields`：类型检查不接受 |
| 43 | [Block / Block Expression](043_block.rs) | 全部 | 3/3 |  |

## Statements & Control Flow

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 44 | [Statement / Let](044_let.rs) | 全部 | 5/5 |  |
| 45 | [Statement / Expression Statement](045_expression_statement.rs) | 全部 | 2/2 |  |
| 46 | [Statement / Shadowing](046_shadowing.rs) | 全部 | 3/3 |  |
| 47 | [Statement / Item Declaration](047_item_declaration.rs) | 部分 | 2/3 | other items：不能解析 |
| 48 | [Conditional / If / Else](048_if_else.rs) | 全部 | 2/2 |  |
| 49 | [Conditional / If Expression](049_if_expression.rs) | 全部 | 2/2 |  |
| 50 | [Loop / Loop](050_loop.rs) | 全部 | 3/3 |  |
| 51 | [Loop / While](051_while.rs) | 全部 | 3/3 |  |
| 52 | [Loop / For](052_for.rs) | 全部 | 3/3 |  |
| 53 | [Loop / Labeled Loop](053_labeled_loop.rs) | 全部 | 2/2 |  |
| 54 | [Jump / Break & Continue](054_break_continue.rs) | 全部 | 3/3 |  |
| 55 | [Jump / Return](055_return.rs) | 全部 | 3/3 |  |

## Pattern Matching

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 56 | [Construct / Match](056_match.rs) | 全部 | 2/2 |  |
| 57 | [Construct / If Let / While Let](057_if_let_while_let.rs) | 全部 | 3/3 |  |
| 58 | [Construct / Let Destructuring](058_let_destructuring.rs) | 全部 | 3/3 |  |
| 59 | [Construct / Let Else](059_let_else.rs) | 全部 | 1/1 |  |
| 60 | [Construct / Parameter Pattern](060_parameter_pattern.rs) | 全部 | 2/2 |  |
| 61 | [Pattern Kind / Literal](061_literal_pattern.rs) | 部分 | 2/4 | characters and strings：类型检查不接受 |
| 62 | [Pattern Kind / Wildcard & Rest](062_wildcard_rest.rs) | 部分 | 3/4 | rest of a tuple：不能解析 |
| 63 | [Pattern Kind / Binding](063_binding_pattern.rs) | 部分 | 2/4 | ref：不能解析 |
| 64 | [Pattern Kind / Tuple & Struct](064_tuple_struct_pattern.rs) | 全部 | 2/2 |  |
| 65 | [Pattern Kind / Enum Variant](065_enum_pattern.rs) | 全部 | 2/2 |  |
| 66 | [Pattern Kind / Array & Slice](066_array_slice_pattern.rs) | 全部 | 2/2 |  |
| 67 | [Pattern Kind / Reference](067_reference_pattern.rs) | 全部 | 3/3 |  |
| 68 | [Pattern Kind / Range](068_range_pattern.rs) | 部分 | 2/3 | characters：不能解析 |
| 69 | [Pattern Kind / Or](069_or_pattern.rs) | 全部 | 3/3 |  |
| 70 | [Match Feature / Guard](070_guard.rs) | 全部 | 3/3 |  |
| 71 | [Match Feature / Exhaustiveness](071_exhaustiveness.rs) | 全部 | 3/3 | 应报 E0004：运行时才发现 |
| 72 | [Match Feature / Binding Mode](072_binding_mode.rs) | 全部 | 2/2 |  |

## Functions & Methods

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 73 | [Function / Definition & Call](073_definition_call.rs) | 全部 | 2/2 |  |
| 74 | [Function / Recursion](074_recursion.rs) | 全部 | 2/2 |  |
| 75 | [Function / Diverging Function](075_diverging.rs) | 全部 | 2/2 |  |
| 76 | [Function / Const Function](076_const_fn.rs) | 部分 | 1/2 | in a type：不能解析 |
| 77 | [Parameter & Return / By Value](077_by_value.rs) | 部分 | 2/3 | String：类型检查不接受 |
| 78 | [Parameter & Return / By Reference](078_by_reference.rs) | 全部 | 2/2 |  |
| 79 | [Parameter & Return / Return Value](079_return_value.rs) | 全部 | 1/1 |  |
| 80 | [Method / Inherent Impl](080_inherent_impl.rs) | 全部 | 2/2 |  |
| 81 | [Method / Receiver](081_receiver.rs) | 全部 | 1/1 |  |
| 82 | [Method / Associated Function & Constant](082_associated.rs) | 部分 | 1/2 | Self and constants：不能解析 |
| 83 | [Method / Method Call](083_method_call.rs) | 全部 | 2/2 |  |

## Ownership & Drop

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 84 | [Move / Move by Assignment](084_move_assignment.rs) | 全部 | 2/2 |  |
| 85 | [Move / Move into Function](085_move_into_function.rs) | 全部 | 2/2 |  |
| 86 | [Move / Partial Move](086_partial_move.rs) | 全部 | 3/3 |  |
| 87 | [Move / Use After Move](087_use_after_move.rs) | 全部 | 3/3 |  |
| 88 | [Copy & Clone / Copy Type](088_copy_type.rs) | 全部 | 3/3 |  |
| 89 | [Copy & Clone / Clone](089_clone.rs) | 部分 | 3/4 | `string`：类型检查不接受 |
| 90 | [Drop / Scope-End Drop](090_scope_end_drop.rs) | 全部 | 9/9 |  |
| 91 | [Drop / Drop Order](091_drop_order.rs) | 全部 | 2/2 |  |
| 92 | [Drop / Drop on Reassignment](092_drop_reassignment.rs) | 全部 | 2/2 |  |
| 93 | [Drop / Moved-From Value](093_moved_from.rs) | 全部 | 1/1 |  |
| 94 | [Drop / User-Defined Drop](094_user_drop.rs) | 全部 | 1/1 |  |
| 95 | [Drop / Explicit Drop & Forget](095_explicit_drop.rs) | 全部 | 3/3 |  |
| 96 | [Drop / Drop During Unwinding](096_unwinding_drop.rs) | 无 | 0/1 | `unwind`：类型检查不接受 |

## Borrowing & Lifetime

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 97 | [Borrow Rule / Shared Borrow](097_shared_borrow.rs) | 全部 | 1/1 |  |
| 98 | [Borrow Rule / Mutable Borrow](098_mutable_borrow.rs) | 全部 | 2/2 |  |
| 99 | [Borrow Rule / Conflict](099_borrow_conflict.rs) | 全部 | 3/3 |  |
| 100 | [Borrow Rule / Non-Lexical Lifetime](100_nll.rs) | 全部 | 1/1 |  |
| 101 | [Borrow Rule / Reborrow](101_reborrow.rs) | 全部 | 3/3 |  |
| 102 | [Borrow Rule / Two-Phase Borrow](102_two_phase_borrow.rs) | 全部 | 1/1 |  |
| 103 | [Reference in Data / Reference Field](103_reference_field.rs) | 全部 | 2/2 |  |
| 104 | [Reference in Data / Returning Reference](104_returning_reference.rs) | 全部 | 2/2 |  |
| 105 | [Reference in Data / Reference in Collection](105_reference_collection.rs) | 部分 | 1/2 | Vec：类型检查不接受 |
| 106 | [Lifetime / Lifetime Annotation](106_lifetime_annotation.rs) | 全部 | 5/5 |  |
| 107 | [Lifetime / Lifetime Elision](107_lifetime_elision.rs) | 全部 | 1/1 |  |
| 108 | [Lifetime / Static Lifetime](108_static_lifetime.rs) | 全部 | 3/3 |  |
| 109 | [Lifetime / Lifetime Bound](109_lifetime_bound.rs) | 全部 | 1/1 |  |
| 110 | [Lifetime / Dangling Reference](110_dangling_reference.rs) | 全部 | 4/4 |  |

## Generics

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 111 | [Generic Item / Generic Function](111_generic_function.rs) | 全部 | 2/2 |  |
| 112 | [Generic Item / Generic Struct & Enum](112_generic_type.rs) | 全部 | 2/2 |  |
| 113 | [Generic Item / Generic Impl](113_generic_impl.rs) | 全部 | 1/1 |  |
| 114 | [Generic Item / Const Generic](114_const_generic.rs) | 无 | 0/1 | `sizes`：不能解析 |
| 115 | [Constraint / Trait Bound](115_trait_bound.rs) | 部分 | 1/2 | traits of the standard library：不能解析 |
| 116 | [Instantiation / Type Inference](116_type_inference.rs) | 部分 | 3/4 | from the result：类型检查不接受 |
| 117 | [Instantiation / Turbofish](117_turbofish.rs) | 部分 | 1/2 | methods：类型检查不接受 |
| 118 | [Instantiation / Monomorphization](118_monomorphization.rs) | 全部 | 1/1 |  |

## Traits

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 119 | [Definition / Trait](119_trait.rs) | 全部 | 2/2 |  |
| 120 | [Definition / Default Method](120_default_method.rs) | 全部 | 1/1 |  |
| 121 | [Definition / Associated Type & Constant](121_associated_type.rs) | 无 | 0/1 | `both`：不能解析 |
| 122 | [Definition / Supertrait](122_supertrait.rs) | 全部 | 2/2 |  |
| 123 | [Definition / Generic Trait](123_generic_trait.rs) | 无 | 0/1 | `two_impls`：不能解析 |
| 124 | [Implementation / Impl for Type](124_impl_for_type.rs) | 全部 | 3/3 |  |
| 125 | [Implementation / Blanket Impl](125_blanket_impl.rs) | 全部 | 1/1 |  |
| 126 | [Implementation / Derive](126_derive.rs) | 部分 | 1/4 | equality and default：不能解析 |
| 127 | [Dispatch / Static Dispatch](127_static_dispatch.rs) | 全部 | 2/2 |  |
| 128 | [Dispatch / Dynamic Dispatch](128_dynamic_dispatch.rs) | 部分 | 1/2 | a trait of the program：不能解析 |
| 129 | [Dispatch / Object Safety](129_object_safety.rs) | 无 | 0/2 | `where_sized`：不能解析；应报 E0038：不能解析 |
| 130 | [Standard Trait / Operator Overloading](130_operator_overloading.rs) | 无 | 0/1 | `operators`：不能解析 |
| 131 | [Standard Trait / Comparison](131_comparison_traits.rs) | 无 | 0/2 | `derived`, `ordering`：不能解析 |
| 132 | [Standard Trait / Formatting](132_formatting_traits.rs) | 无 | 0/2 | `display`, `debug`：不能解析 |
| 133 | [Standard Trait / Conversion](133_conversion_traits.rs) | 无 | 0/3 | `from_into`, `try_from`, `as_ref`：不能解析 |
| 134 | [Standard Trait / Others](134_other_traits.rs) | 全部 | 2/2 |  |

## Closures

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 135 | [Capture / By Shared Reference](135_capture_shared.rs) | 全部 | 2/2 |  |
| 136 | [Capture / By Mutable Reference](136_capture_mutable.rs) | 全部 | 2/2 |  |
| 137 | [Capture / By Value](137_capture_value.rs) | 全部 | 3/3 |  |
| 138 | [Capture / Disjoint Field Capture](138_disjoint_capture.rs) | 全部 | 2/2 |  |
| 139 | [Call Trait / Fn](139_fn_trait.rs) | 部分 | 1/2 | as a bound：不能解析 |
| 140 | [Call Trait / FnMut](140_fn_mut.rs) | 部分 | 1/3 | as a bound：不能解析 |
| 141 | [Call Trait / FnOnce](141_fn_once.rs) | 部分 | 2/3 | as a bound：不能解析 |
| 142 | [Closure as Value / Closure Parameter](142_closure_parameter.rs) | 部分 | 1/2 | generic：不能解析 |
| 143 | [Closure as Value / Returning Closure](143_returning_closure.rs) | 部分 | 2/3 | impl Fn：不能解析 |
| 144 | [Closure as Value / Stored Closure](144_stored_closure.rs) | 部分 | 2/4 | generic field and Vec：不能解析 |
| 145 | [Closure as Value / Coercion to Function Pointer](145_closure_to_pointer.rs) | 无 | 0/2 | `coercion`：不能解析；应报 E0308：不能解析 |
| 146 | [Closure as Value / Type Annotation](146_closure_annotation.rs) | 全部 | 2/2 |  |

## Error Handling

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 147 | [Panic / Explicit Panic](147_explicit_panic.rs) | 全部 | 4/4 |  |
| 148 | [Panic / Assertion](148_assertion.rs) | 全部 | 2/2 |  |
| 149 | [Panic / Implicit Panic](149_implicit_panic.rs) | 全部 | 5/5 |  |
| 150 | [Panic / Unwinding & Abort](150_unwinding.rs) | 全部 | 1/1 |  |
| 151 | [Recoverable Error / Option](151_option.rs) | 全部 | 2/2 |  |
| 152 | [Recoverable Error / Result](152_result.rs) | 部分 | 2/3 | `parse`：类型检查不接受 |
| 153 | [Recoverable Error / Question Mark](153_question_mark.rs) | 无 | 0/2 | `option`, `result`：不能解析 |
| 154 | [Recoverable Error / Unwrap & Expect](154_unwrap_expect.rs) | 无 | 0/3 | `values`, `expect_none`：类型检查不接受；`unwrap_error`：**结果不同** |
| 155 | [Recoverable Error / Combinator](155_combinator.rs) | 全部 | 2/2 |  |
| 156 | [Recoverable Error / Error Type](156_error_type.rs) | 无 | 0/1 | `message`：不能解析 |
| 157 | [Program Exit / Exit Code](157_exit_code__exit_1.rs) | 部分 | 2/3 | `main`：类型检查不接受 |

## Standard Library

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 158 | [Smart Pointer / Box<T>](158_box.rs) | 部分 | 2/3 | slices and trait objects：不能解析 |
| 159 | [Smart Pointer / Rc<T> & Weak<T>](159_rc_weak.rs) | 全部 | 3/3 |  |
| 160 | [Interior Mutability / Cell<T>](160_cell.rs) | 全部 | 1/1 |  |
| 161 | [Interior Mutability / RefCell<T>](161_refcell.rs) | 全部 | 2/2 |  |
| 162 | [Collection / Vec<T>](162_vec.rs) | 全部 | 3/3 |  |
| 163 | [Collection / String](163_string.rs) | 无 | 0/2 | `build`, `equal`：类型检查不接受 |
| 164 | [Collection / Map & Set](164_map_set.rs) | 无 | 0/3 | `hash_map`, `hash_set`, `btree_map`：类型检查不接受 |
| 165 | [Collection / Other Collection](165_other_collections.rs) | 无 | 0/3 | `deque`, `heap`, `linked_list`：类型检查不接受 |
| 166 | [Iterator / Iterator Trait](166_iterator_trait.rs) | 无 | 0/2 | `next`, `for`：类型检查不接受 |
| 167 | [Iterator / For-Loop Desugaring](167_for_desugaring.rs) | 无 | 0/2 | `by_hand`, `into_iterator`：不能解析 |
| 168 | [Iterator / Adaptor & Consumer](168_adaptor_consumer.rs) | 无 | 0/3 | `collect`, `sum`, `fold`：类型检查不接受 |
| 169 | [I/O / Standard Output](169_standard_output.rs) | 无 | 0/1 | `print`：不能解析 |
| 170 | [I/O / Standard Input](170_standard_input.rs) | 无 | 0/1 | `empty_input`：类型检查不接受 |
| 171 | [I/O / File](171_file.rs) | 无 | 0/1 | `write_and_read`：不能解析 |
| 172 | [Utility / Memory Function](172_memory_function.rs) | 部分 | 2/3 | `size_of`：类型检查不接受 |
| 173 | [Utility / Integer Method](173_integer_method.rs) | 部分 | 1/4 | `wrapping`, `checked`, `abs_pow`：类型检查不接受 |
| 174 | [Utility / Formatting](174_formatting.rs) | 无 | 0/1 | `format`：不能解析 |

## Macros

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 175 | [Declarative Macro / macro_rules!](175_macro_rules.rs) | 无 | 0/2 | `expression`, `repetition`：不能解析 |
| 176 | [Procedural Macro / Derive Macro](176_derive_macro.rs) | 无 | 0/1 | `derive`：不能解析 |
| 177 | [Procedural Macro / Attribute Macro](177_attribute_macro.rs) | 无 | 0/1 | `attribute`：不能解析 |
| 178 | [Procedural Macro / Function-Like Macro](178_function_like_macro.rs) | 无 | 0/1 | `count_tokens`：不能解析 |
| 179 | [Standard Macro / Other](179_other_macros.rs) | 无 | 0/3 | `dbg`, `compile_time`, `include`：不能解析 |
| 180 | [Attribute / Conditional Compilation](180_conditional_compilation.rs) | 无 | 0/2 | `cfg`, `cfg_macro`：不能解析 |
| 181 | [Attribute / Other Attribute](181_other_attributes.rs) | 部分 | 1/2 | must_use：不能解析 |

## Module & Global

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 182 | [Module / Module Definition](182_module.rs) | 全部 | 2/2 |  |
| 183 | [Module / Path](183_path.rs) | 全部 | 1/1 |  |
| 184 | [Module / Use Declaration](184_use.rs) | 部分 | 2/3 | standard library：类型检查不接受 |
| 185 | [Module / Visibility](185_visibility.rs) | 部分 | 1/4 | pub(super)：不能解析；应报 E0603：**没有拒绝**；应报 E0616：**没有拒绝** |
| 186 | [Crate / Crate & Dependency](186_crate.rs) | 无 | 0/1 | `dependency`：不能解析 |
| 187 | [Global Item / Constant](187_constant.rs) | 全部 | 4/4 |  |
| 188 | [Global Item / Static](188_static.rs) | 全部 | 2/2 |  |
| 189 | [Global Item / Mutable Static](189_mutable_static.rs) | 全部 | 1/1 |  |
| 190 | [Global Item / Type Alias](190_type_alias.rs) | 全部 | 4/4 |  |

## Concurrency & Async

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 191 | [Thread / Spawn & Join](191_spawn_join.rs) | 无 | 0/2 | `join`, `panic_in_thread`：类型检查不接受 |
| 192 | [Thread / Scoped Thread](192_scoped_thread.rs) | 无 | 0/1 | `scope`：类型检查不接受 |
| 193 | [Shared State / Arc<T>](193_arc.rs) | 无 | 0/1 | `shared`：类型检查不接受 |
| 194 | [Shared State / Lock](194_lock.rs) | 无 | 0/2 | `mutex`, `rwlock`：类型检查不接受 |
| 195 | [Shared State / Atomic](195_atomic.rs) | 无 | 0/1 | `fetch_add`：类型检查不接受 |
| 196 | [Message Passing / Channel](196_channel.rs) | 无 | 0/1 | `send_receive`：类型检查不接受 |
| 197 | [Marker Trait / Send & Sync](197_send_sync.rs) | 无 | 0/2 | `send`：不能解析；应报 E0277：类型检查不接受 |
| 198 | [Async / Async Function](198_async_function.rs) | 无 | 0/2 | `ready_at_once`, `nothing_runs_before_poll`：不能解析 |
| 199 | [Async / Await & Future](199_await_future.rs) | 无 | 0/1 | `polls`：不能解析 |
| 200 | [Async / Executor](200_executor.rs) | 无 | 0/1 | `two_tasks`：不能解析 |

## Unsafe & FFI

| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |
| --- | --- | --- | --- | --- |
| 201 | [Unsafe Code / Unsafe Block](201_unsafe_block.rs) | 全部 | 2/2 |  |
| 202 | [Unsafe Code / Unsafe Function & Trait](202_unsafe_function.rs) | 部分 | 1/2 | `send`：类型检查不接受 |
| 203 | [Raw Pointer Operation / Creation](203_raw_creation.rs) | 全部 | 1/1 |  |
| 204 | [Raw Pointer Operation / Dereference](204_raw_dereference.rs) | 全部 | 2/2 |  |
| 205 | [Raw Pointer Operation / Pointer Arithmetic](205_pointer_arithmetic.rs) | 全部 | 1/1 |  |
| 206 | [Unsafe Operation / Union Field Access](206_union_access.rs) | 无 | 0/1 | `float_bits`：不能解析 |
| 207 | [Unsafe Operation / Mutable Static Access](207_mutable_static_access.rs) | 全部 | 1/1 |  |
| 208 | [Unsafe Operation / Memory Operation](208_memory_operation.rs) | 部分 | 2/3 | `transmute`：**运行时卡住** |
| 209 | [FFI / Extern Function](209_extern_function.rs) | 无 | 0/1 | `libc`：不能解析 |
| 210 | [FFI / Exported Function](210_exported_function.rs) | 无 | 0/1 | `call_and_pointer`：不能解析 |
| 211 | [FFI / C Layout](211_c_layout.rs) | 无 | 0/2 | `offsets`, `value`：不能解析 |
| 212 | [Inline Assembly / asm!](212_asm.rs) | 无 | 0/1 | `nop`：不能解析 |
