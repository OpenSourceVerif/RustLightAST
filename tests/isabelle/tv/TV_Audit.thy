theory TV_Audit
  imports TV_Specialization_Test "RustLight_TV.TV_Semantic_Props" TV_Contract_Test TV_F1_Test TV_Generic_Test TV_Marker_Test
    TV_Mutant_Test TV_Trait_Test TV_Tree_Test TV_Scope_Test TV_Unified_Test
    "RustLight_TV.TV_Effects" TV_Layer2_Test TV_Layer2_Regression
begin

section \<open>Proof dependency regression\<close>

text \<open>Source fixtures are allowed to use code evaluation. Symbolic rules
  and their algebraic tests must be independent of that oracle.\<close>

ML \<open>
local
  val symbolic = @{thms
    resume_owner rejoin_caller cleanup_keeps_resource return_resources release_shared take_box
    transfer_param typed_identity mut_keeps_shared duplicate_box_rejected moved_value_unavailable
    shared_cell_is_not_box peano_layout.cyclic_input_rejected peano_layout.wrong_kind_rejected
    peano_layout.chain_result
    raw_write_effect resource_frame represented_frame stable_represented represented_clone_frame
    stable_fixed fixed_accessI stable_pair stable_list root_compatible located_ok located_read
    stable_box box_accessI deps_loan loan_ok loan_compatible loan_conflict stable_ref borrow
    end_loan reborrow wf_with_resources certified_field assemble_field assembled_fields
    assembled_layout bytes_wf wf_rel_option unique_rel_option
    write_agrees represented_write_frame copy_located writable_observed move_located install_value
    move_to_slot drop_agrees assign_located allocate_box allocate_rc clone_rc_owner
    clone_owned clone_nested_rc
    wf_rel_fn apply_fn wf_captures closure_repI function_itemI rc_target rc_functionE
    call_shared_fn quiet_frame bool_invoke bool_shared_invoke repeat_shared captured_call
    bool_closureI identity_callback capture_read comp_callback comp_many
    fn_return_iff return_target_iff return_source_iff return_spec_full refined_call
    interface_iff caller_keeps input_loan update_and_return method_contractD checked_instance_contract
    peano_layout.rep_wf peano_layout.rep_unique peano_layout.rep_step peano_layout.legal_iff
    peano_layout.rep_exact peano_layout.rep_frame peano_layout.member_rank peano_layout.no_cycle
    peano_layout.chain_length peano_layout.depth_bound peano_layout.release_exact
    peano_layout.drop_exact peano_layout.add_successor peano_layout.all_inputs
    peano_layout.clone_exact peano_layout.rep_clone ctor_path_call peano_layout.target_total
    peano_layout.source_total peano_layout.finish_chain peano_layout.next_run peano_layout.next_correct
    closed_observation validation_batch_length validation_batch_append validation_call_witness
    validation_definition_gate validation_library_stable
    checked_definitions_no_assumptions checked_trait_available
    specialize_from_template pending_assignment_panic
    reaches_protect spec_trait_call spec_function_item spec_clone_receiver spec_closure_body
    spec_let spec_checks_concrete specialize_generic specialization_uses_no_assumptions checked_generic_body
    checked_instance_evidence checked_trait_node checked_entry_prepared
    failed_instance_stuck method_checked_dispatch method_rejection_preserves_memory
    stack_allocation_fresh heap_allocation_fresh move_capture_uses_transfer
    move_capture_places move_capture_lookup callable_place_read_only
    rc_closure_target move_closure_call closure_new_slots_dead
    move_closure_layout validation_timeout_tag validation_observation_stable
    validation_batch_stable validation_stack_retired validation_bool_exact
    validation_panic_exact validation_int_exact validation_row_exact
    checked_entry_run move_expr_layout
    action_ext action_monad_laws
    eval_call_with_types_no_types instance_no_types eval_call_with_types_prepared instance_bodyI tv_prepared_one tv_var_transfer transfer_copy transfer_move
    eval_call_with_types_mono eval_call_with_types_determinate eval_call_with_types_grows eval_call_with_types_keeps_dead eval_call_with_types_keeps_heap_dead
    instance_reaches_iff instance_new_slots_dead
    live_allocated writable_root_live readable_live writable_live replace_root_iff
    readable_iff writable_iff read_denied write_denied move_denied replace_at_defined updated_root other_root
    replace_root_extends read_write_iff place_calls_iff rc_not_mutable heap_kind_matters parameter_writable
    cleanup_from_scope scope_at cleanup_shape moved_cleanup move_then_cleanup
    drop_shape drop_no_owners drop_stack dead_heap_access release_dead
    rc_read_only clone_rc_increments clone_rc_other clone_frame_agrees clone_val_frame drop_rc_shared drop_rc_decrements last_owner_frees
    tv_assign cleanup_preserves_rep drop_frame cleanup_frame cleanup_heap_dead eval_call_keeps_heap_dead
    protect_normal operands_normal reaches_operands protect_pending_panic unwind_boundary_panic unwind_boundary_other
    reaches_scope tv_block_cons tv_block_nil tv_stmt_let_var tv_stmt_expr tv_arm_hit
    dead_access moved_access allocation_preserves_dead retire_shape retire_before retire_after
    retired_root retired_unreadable finish_call_success finish_call_other finish_callE
    successful_call new_slots_dead retire_observation call_dependencies represented_after_call
    no_local_reference eval_fuel_keeps_dead eval_call_keeps_dead exec_call_stack
    exec_represented_after_call tv_fn_one eval_call_mono eval_call_extends retire_writes_only
    validated_all_interpretations validated_call validate_by_spec
    fn_refinement_fuel fn_refinement_partial partial_refinement_observation
    fn_refinement_observation validated_dispatch missing_instance
    wf_rel_list unique_rel_list flag_layout.wf_rel_tree flag_layout.unique_rel_tree
    wf_struct wf_tuple wf_ctor resource_join list_resources_ok
    flag_layout.owned_siblings flag_layout.owned_tree_frame
    copy_spec_iff primitive_comparisons clone_box clone_pair clone_box_rc clone_shared
    total_clone_partial clone_val_refines moved_box_contents write_effect frame_disjoint_write
    heap_unchanged_is_insufficient shared_clone_not_fresh shared_resource_pair
    sibling_loans overlapping_loan_rejected place_coverage by_place_correct
    by_value_correct by_mut_ref_correct countdown_correct bool_tv box_bool_tv
    of_bool_total nat_implements swapped_rejected panic_rejected collapsed_cannot_refine
    reject_erased_certificate reject_vacuous_certificate
    rejects_overflow rejects_empty_input rejects_wrong_calling_convention}
  val concrete = @{thms specialize_examples specialization_negatives pending_assignment_tests peano_frontend next_nat_validated next_nat_ioe generated_comp
    unwind_caller_box unwind_orphan_visible unwind_pending_rc
    named_call_no_temporary named_generic_instance
    bump_actual keep_actual nested_actual leak_actual
    field_borrow_boundary rc_move_boundary demo_return nested_block_boundary extended_borrow_boundary
    mixed_temp_boundary extended_borrow_result overwrite_owns partial_transfer rc_in_flight discarded_box nested_early_return deep_release
    inc_concrete bump_concrete count_concrete field_call
    make_pair_box_validated rejects_plus_two rejects_no_write rejects_bad_base rejects_panic
    original_violates_marker fixed_passes_marker}
  fun check ths =
    if Thm_Deps.has_skip_proof ths then error "Skipped TV proof"
    else if exists (fn th => not (null (Thm.hyps_of th))) ths then error "Undischarged TV hypothesis"
    else map (fn ((name,_),_) => name) (Thm_Deps.all_oracles ths) |> distinct (op =)
  val _ = if null (check symbolic) then () else error "Unexpected oracle in symbolic TV proofs"
  val _ = if forall (fn n => n = "Code_Generator.holds_by_evaluation") (check concrete)
          then () else error "Unexpected oracle in a TV fixture"
  val _ = writeln ("TV proof checks passed: " ^ string_of_int (length symbolic) ^
                   " symbolic facts, " ^ string_of_int (length concrete) ^ " fixture facts")
in end
\<close>

end
