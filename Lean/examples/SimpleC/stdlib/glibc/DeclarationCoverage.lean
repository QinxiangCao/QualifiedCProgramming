import SimpleC.stdlib.glibc.horspool_dynamic_lib
import SimpleC.stdlib.glibc.horspool_memmem_lib
import SimpleC.stdlib.glibc.horspool_memmem_rel_lib
import SimpleC.stdlib.glibc.memmove_contract_lib
import SimpleC.stdlib.glibc.memmove_lib
import SimpleC.stdlib.glibc.memmove_model
import SimpleC.stdlib.glibc.strlen_word_lib
import SimpleC.stdlib.glibc.strlen_memory
import SimpleC.stdlib.glibc.strstr_lib
import SimpleC.stdlib.glibc.strstr_tw_bridge_lib
import SimpleC.stdlib.glibc.two_way_dynamic_lib
import SimpleC.stdlib.glibc.two_way_rel_lib
import SimpleC.stdlib.musl.monad.search_cursor_refinement
import SimpleC.stdlib.musl.monad.two_way_rel_lib
import SimpleC.stdlib.musl.strstr_rel_lib

#check SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator
#check SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes
#check SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_probe_result
#check SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring
#check SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_probe_result
#check SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from
#check SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result
#check SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at
#check SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs
#check SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before
#check SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result
#check SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix
#check SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final
#check SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset
#check SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result
#check SimpleC.stdlib.glibc.horspool_memmem_lib.hp_rightmost
#check SimpleC.stdlib.glibc.horspool_memmem_lib.hp_match_at
#check SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash
#check SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_body
#check SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_valid_skip
#check SimpleC.stdlib.glibc.memmove_lib.mm_cells
#check SimpleC.stdlib.glibc.memmove_lib.mm_lookup
#check SimpleC.stdlib.glibc.memmove_lib.mm_in
#check SimpleC.stdlib.glibc.memmove_lib.mm_separated
#check SimpleC.stdlib.glibc.memmove_lib.mm_initialized
#check SimpleC.stdlib.glibc.memmove_model.mm_memory
#check SimpleC.stdlib.glibc.memmove_model.mm_write
#check SimpleC.stdlib.glibc.memmove_contract_lib.mm_forward_ok
#check SimpleC.stdlib.glibc.memmove_lib.mm_access
#check SimpleC.stdlib.glibc.memmove_model.mm_snapshot
#check SimpleC.stdlib.glibc.strlen_word_lib.sl_addr
#check SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string
#check SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string_exact
#check SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches
#check SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix
#check SimpleC.stdlib.glibc.strlen_word_lib.sl_byte
#check SimpleC.stdlib.glibc.strlen_word_lib.sl_found
#check SimpleC.stdlib.glibc.strstr_lib.gs_bytes
#check SimpleC.stdlib.glibc.strstr_lib.gs_inputs
#check SimpleC.stdlib.glibc.strstr_lib.gs_strchr
#check SimpleC.stdlib.glibc.strstr_lib.gs_probe
#check SimpleC.stdlib.glibc.strstr_lib.gs_short
#check SimpleC.stdlib.glibc.strstr_lib.gs_word
#check SimpleC.stdlib.glibc.strstr_lib.gs_lag
#check SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame
#check SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_post
#check SimpleC.stdlib.glibc.two_way_rel_lib.no_occur
#check SimpleC.stdlib.glibc.two_way_rel_lib.first_occur
#check SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_piece
#check SimpleC.stdlib.glibc.two_way_rel_lib.maketuple
#check SimpleC.stdlib.glibc.two_way_rel_lib.applyf
#check SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result
#check SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog
#check SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind
#check SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind
#check SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_cond
#check SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip
#check SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match
#check SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec
#check SimpleC.stdlib.glibc.two_way_rel_lib.matched_range
#check SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix
#check SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound
#check SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from
#check SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left
#check SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right
#check SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from
#check SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left
#check SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right
#check SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization
#check SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog
#check SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_phase
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_from_right
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_right
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_state
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_after_right
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_from_left
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_after_left
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_left
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_left_f
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_right_f
#check SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_loop_body
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_loop_body
#check SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_after_right
#check SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_after_left
#check SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_loop_body
#check SimpleC.stdlib.glibc.two_way_rel_lib.match_loop_body
#check SimpleC.stdlib.glibc.two_way_rel_lib.last_occ_before
#check SimpleC.stdlib.glibc.two_way_rel_lib.pattern_period
#check SimpleC.stdlib.glibc.two_way_rel_lib.no_match_at
#check SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_ret
#check SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_rev_from_state
#check SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_choose_with_ms
#check SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_cal
#check SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_state
#check SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_cal_body
#check SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_fwd_from_state
#check SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_rev_from
#check SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_rev
#check SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_fwd
#check SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_eq
#check SimpleC.stdlib.musl.monad.search_cursor_refinement.search_cursor
#check SimpleC.stdlib.musl.monad.search_cursor_refinement.search_right_cursor
#check SimpleC.stdlib.musl.monad.search_cursor_refinement.search_left_cursor
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.maketuple
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_fwd
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_rev
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_fwd_from_state
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_rev_from_state
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.critical_factorization_prog
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.matched_range
#check SimpleC.stdlib.musl.strstr_rel_lib.no_match_before
#check SimpleC.stdlib.musl.strstr_rel_lib.strstr_result
#check SimpleC.stdlib.musl.strstr_rel_lib.memchr_zero_result
#check SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes
#check SimpleC.stdlib.musl.strstr_rel_lib.strchr_result
#check SimpleC.stdlib.musl.strstr_rel_lib.rolling2
#check SimpleC.stdlib.musl.strstr_rel_lib.needle2
#check SimpleC.stdlib.musl.strstr_rel_lib.rolling3
#check SimpleC.stdlib.musl.strstr_rel_lib.needle3
#check SimpleC.stdlib.musl.strstr_rel_lib.rolling4
#check SimpleC.stdlib.musl.strstr_rel_lib.needle4
#check SimpleC.stdlib.musl.strstr_rel_lib.memcmp_zero
#check SimpleC.stdlib.musl.strstr_rel_lib.byteset_prefix
#check SimpleC.stdlib.musl.strstr_rel_lib.shift_prefix
#check SimpleC.stdlib.musl.strstr_rel_lib.matched_range
#check SimpleC.stdlib.musl.strstr_rel_lib.right_half_matched
#check SimpleC.stdlib.musl.strstr_rel_lib.maxsuf_cut_index64
#check SimpleC.stdlib.musl.strstr_rel_lib.critical_search_split
#check SimpleC.stdlib.musl.strstr_rel_lib.periodic_memory_state
#check SimpleC.stdlib.musl.strstr_rel_lib.string_period
#check SimpleC.stdlib.musl.strstr_rel_lib.critical_min_local
#check SimpleC.stdlib.musl.strstr_rel_lib.critical_split
#check SimpleC.stdlib.musl.strstr_rel_lib.least_string_period
#check SimpleC.stdlib.musl.strstr_rel_lib.local_period
#check SimpleC.stdlib.musl.strstr_rel_lib.first_byte_at
#check SimpleC.stdlib.musl.strstr_rel_lib.first_substring
#check SimpleC.stdlib.musl.strstr_rel_lib.substring_at
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.match_cond
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_ret
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_choose_with_ms
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_cal
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_state
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_cal_body
#check SimpleC.stdlib.musl.monad.search_cursor_refinement.left_program
#check SimpleC.stdlib.musl.monad.search_cursor_refinement.cursor_config
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.two_way_generic_prog
#check SimpleC.stdlib.musl.monad.search_cursor_refinement.cursor_program
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_periodic_from
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_from
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_loop_body
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.valid_skip
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.match_loop_body
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.match_right
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.match_left
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.match_left_f
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.match_right_f
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.no_match_at
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_periodic_loop_body
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_loop_body
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_state
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_from_right
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_after_right
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_from_left
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_after_left
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_phase
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.repetitive_split
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_periodic_from_left
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_from_left
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_after_left
#check SimpleC.stdlib.musl.monad.search_cursor_refinement.right_program
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_from_right
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_periodic_from_right
#check SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_after_right

/- Definitional equality checks for the 39 exactly source-identical copies. -/
example (A : Type u) (B : Type v) : @SimpleC.stdlib.musl.monad.two_way_rel_lib.maketuple A B = @SimpleC.stdlib.glibc.two_way_rel_lib.maketuple A B := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_fwd = SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_fwd := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_rev = SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_rev := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_fwd_from_state = SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_fwd_from_state := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_rev_from_state = SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_rev_from_state := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.critical_factorization_prog = SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.matched_range = SimpleC.stdlib.glibc.two_way_rel_lib.matched_range := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.match_cond = SimpleC.stdlib.glibc.two_way_rel_lib.match_cond := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_ret = SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_ret := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_choose_with_ms = SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_choose_with_ms := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_cal = SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_cal := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_state = SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_state := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_cal_body = SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_cal_body := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.two_way_generic_prog = SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_periodic_from = SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_from = SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_loop_body = SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_loop_body := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.valid_skip = SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.match_loop_body = SimpleC.stdlib.glibc.two_way_rel_lib.match_loop_body := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.match_right = SimpleC.stdlib.glibc.two_way_rel_lib.match_right := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.match_left = SimpleC.stdlib.glibc.two_way_rel_lib.match_left := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.match_left_f = SimpleC.stdlib.glibc.two_way_rel_lib.match_left_f := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.match_right_f = SimpleC.stdlib.glibc.two_way_rel_lib.match_right_f := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.no_match_at = SimpleC.stdlib.glibc.two_way_rel_lib.no_match_at := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_periodic_loop_body = SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_loop_body := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_loop_body = SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_loop_body := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_state = SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_state := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_from_right = SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_from_right := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_after_right = SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_after_right := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_from_left = SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_from_left := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_after_left = SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_after_left := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_phase = SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_phase := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.repetitive_split = SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_periodic_from_left = SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_from_left = SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_after_left = SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_after_left := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_from_right = SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_periodic_from_right = SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right := rfl
example : SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_after_right = SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_after_right := rfl

/- All selected model declarations must remain free of proof placeholders. -/
#print axioms SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator
#print axioms SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes
#print axioms SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_probe_result
#print axioms SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring
#print axioms SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_probe_result
#print axioms SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from
#print axioms SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result
#print axioms SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at
#print axioms SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs
#print axioms SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before
#print axioms SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result
#print axioms SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix
#print axioms SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final
#print axioms SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset
#print axioms SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result
#print axioms SimpleC.stdlib.glibc.horspool_memmem_lib.hp_rightmost
#print axioms SimpleC.stdlib.glibc.horspool_memmem_lib.hp_match_at
#print axioms SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash
#print axioms SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_body
#print axioms SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_valid_skip
#print axioms SimpleC.stdlib.glibc.memmove_lib.mm_cells
#print axioms SimpleC.stdlib.glibc.memmove_lib.mm_lookup
#print axioms SimpleC.stdlib.glibc.memmove_lib.mm_in
#print axioms SimpleC.stdlib.glibc.memmove_lib.mm_separated
#print axioms SimpleC.stdlib.glibc.memmove_lib.mm_initialized
#print axioms SimpleC.stdlib.glibc.memmove_model.mm_memory
#print axioms SimpleC.stdlib.glibc.memmove_model.mm_write
#print axioms SimpleC.stdlib.glibc.memmove_contract_lib.mm_forward_ok
#print axioms SimpleC.stdlib.glibc.memmove_lib.mm_access
#print axioms SimpleC.stdlib.glibc.memmove_model.mm_snapshot
#print axioms SimpleC.stdlib.glibc.strlen_word_lib.sl_addr
#print axioms SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string
#print axioms SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string_exact
#print axioms SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches
#print axioms SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix
#print axioms SimpleC.stdlib.glibc.strlen_word_lib.sl_byte
#print axioms SimpleC.stdlib.glibc.strlen_word_lib.sl_found
#print axioms SimpleC.stdlib.glibc.strstr_lib.gs_bytes
#print axioms SimpleC.stdlib.glibc.strstr_lib.gs_inputs
#print axioms SimpleC.stdlib.glibc.strstr_lib.gs_strchr
#print axioms SimpleC.stdlib.glibc.strstr_lib.gs_probe
#print axioms SimpleC.stdlib.glibc.strstr_lib.gs_short
#print axioms SimpleC.stdlib.glibc.strstr_lib.gs_word
#print axioms SimpleC.stdlib.glibc.strstr_lib.gs_lag
#print axioms SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_post
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.no_occur
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.first_occur
#print axioms SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_piece
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.maketuple
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.applyf
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_cond
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.matched_range
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_phase
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_from_right
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_right
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_state
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_after_right
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_from_left
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_after_left
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_left
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_left_f
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_right_f
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_loop_body
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_loop_body
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_after_right
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_after_left
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_loop_body
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.match_loop_body
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.last_occ_before
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.pattern_period
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.no_match_at
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_ret
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_rev_from_state
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_choose_with_ms
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_cal
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_state
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_cal_body
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_fwd_from_state
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_rev_from
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_rev
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_fwd
#print axioms SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_eq
#print axioms SimpleC.stdlib.musl.monad.search_cursor_refinement.search_cursor
#print axioms SimpleC.stdlib.musl.monad.search_cursor_refinement.search_right_cursor
#print axioms SimpleC.stdlib.musl.monad.search_cursor_refinement.search_left_cursor
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.maketuple
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_fwd
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_rev
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_fwd_from_state
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_rev_from_state
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.critical_factorization_prog
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.matched_range
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.no_match_before
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.strstr_result
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.memchr_zero_result
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.strchr_result
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.rolling2
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.needle2
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.rolling3
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.needle3
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.rolling4
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.needle4
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.memcmp_zero
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.byteset_prefix
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.shift_prefix
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.matched_range
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.right_half_matched
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.maxsuf_cut_index64
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.critical_search_split
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.periodic_memory_state
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.string_period
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.critical_min_local
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.critical_split
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.least_string_period
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.local_period
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.first_byte_at
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.first_substring
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.substring_at
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.match_cond
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_ret
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_choose_with_ms
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_cal
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_state
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.maxsuf_cal_body
#print axioms SimpleC.stdlib.musl.monad.search_cursor_refinement.left_program
#print axioms SimpleC.stdlib.musl.monad.search_cursor_refinement.cursor_config
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.two_way_generic_prog
#print axioms SimpleC.stdlib.musl.monad.search_cursor_refinement.cursor_program
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_periodic_from
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_from
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_loop_body
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.valid_skip
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.match_loop_body
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.match_right
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.match_left
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.match_left_f
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.match_right_f
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.no_match_at
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_periodic_loop_body
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_loop_body
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_state
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_from_right
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_after_right
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_from_left
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.match_periodic_after_left
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_phase
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.repetitive_split
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_periodic_from_left
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_from_left
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_after_left
#print axioms SimpleC.stdlib.musl.monad.search_cursor_refinement.right_program
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_from_right
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_periodic_from_right
#print axioms SimpleC.stdlib.musl.monad.two_way_rel_lib.generic_match_after_right

/- Required module-export support, outside the initial lexical closure. -/
#check SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_char
#print axioms SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_char
#check SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string
#print axioms SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string
