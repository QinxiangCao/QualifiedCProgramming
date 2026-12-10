import SimpleC.stdlib.glibc.two_way_rel_lib

universe u v
namespace SimpleC.stdlib.musl.monad.two_way_rel_lib

/- These selected source definitions are identical to the glibc copies,
   including their parameter order and monadic bodies. Definitions preserve
   the musl module paths; unselected source lemmas remain outside scope. -/
def maketuple {A : Type u} {B : Type v} (a : A) (b : B) : A × B := SimpleC.stdlib.glibc.two_way_rel_lib.maketuple a b
noncomputable def maxsuf_fwd := SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_fwd
noncomputable def maxsuf_rev := SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_rev
noncomputable def maxsuf_fwd_from_state := SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_fwd_from_state
noncomputable def maxsuf_rev_from_state := SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_rev_from_state
noncomputable def critical_factorization_prog := SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog
noncomputable def matched_range := SimpleC.stdlib.glibc.two_way_rel_lib.matched_range
noncomputable def match_cond := SimpleC.stdlib.glibc.two_way_rel_lib.match_cond
noncomputable def maxsuf_ret := SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_ret
noncomputable def maxsuf_choose_with_ms := SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_choose_with_ms
noncomputable def maxsuf_cal := SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_cal
noncomputable def maxsuf_state := SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_state
noncomputable def maxsuf_cal_body := SimpleC.stdlib.glibc.two_way_rel_lib.maxsuf_cal_body
noncomputable def two_way_generic_prog := SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog
noncomputable def generic_match_periodic_from := SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from
noncomputable def generic_match_from := SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from
noncomputable def generic_match_loop_body := SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_loop_body
noncomputable def valid_skip := SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip
noncomputable def match_loop_body := SimpleC.stdlib.glibc.two_way_rel_lib.match_loop_body
noncomputable def match_right := SimpleC.stdlib.glibc.two_way_rel_lib.match_right
noncomputable def match_left := SimpleC.stdlib.glibc.two_way_rel_lib.match_left
noncomputable def match_left_f := SimpleC.stdlib.glibc.two_way_rel_lib.match_left_f
noncomputable def match_right_f := SimpleC.stdlib.glibc.two_way_rel_lib.match_right_f
noncomputable def no_match_at := SimpleC.stdlib.glibc.two_way_rel_lib.no_match_at
noncomputable def generic_match_periodic_loop_body := SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_loop_body
noncomputable def match_periodic_loop_body := SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_loop_body
noncomputable def match_periodic_state := SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_state
noncomputable def match_periodic_from_right := SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_from_right
noncomputable def match_periodic_after_right := SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_after_right
noncomputable def match_periodic_from_left := SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_from_left
noncomputable def match_periodic_after_left := SimpleC.stdlib.glibc.two_way_rel_lib.match_periodic_after_left
noncomputable def generic_match_phase := SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_phase
noncomputable def repetitive_split := SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split
noncomputable def generic_match_periodic_from_left := SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left
noncomputable def generic_match_from_left := SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left
noncomputable def generic_match_after_left := SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_after_left
noncomputable def generic_match_from_right := SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right
noncomputable def generic_match_periodic_from_right := SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right
noncomputable def generic_match_after_right := SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_after_right

end SimpleC.stdlib.musl.monad.two_way_rel_lib
