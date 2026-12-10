theory StateRelBasic_Test
  imports MonadLib.StateRelBasic
begin

lemma state_result_types_are_independent:
  "StateRelMonad.bind (StateRelBasic.get' (\<lambda>s::nat. s > 0))
      (\<lambda>b. StateRelMonad.ret (if b then (4::int) else -4)) 3 4 3"
  by (auto simp: StateRelBasic.get'_def StateRelBasic.get_def
      StateRelMonad.bind_def StateRelMonad.ret_def)

lemma nondeterministic_choice_keeps_both_results:
  "choice (StateRelMonad.ret (3::nat)) (StateRelMonad.ret 7) () 3 () \<and>
   choice (StateRelMonad.ret (3::nat)) (StateRelMonad.ret 7) () 7 ()"
  by (simp add: choice_def StateRelMonad.ret_def)

lemma failed_test_has_no_transition:
  "\<not> test' False (s::nat) () t"
  by (simp add: test'_def)

lemma update_keeps_relational_nondeterminism:
  "update (\<lambda>s::nat. \<lambda>t. t = s+1 \<or> t = s+2) 3 () 4 \<and>
   update (\<lambda>s::nat. \<lambda>t. t = s+1 \<or> t = s+2) 3 () 5"
  by (simp add: update_def)

lemma bind_uses_intermediate_state:
  "StateRelMonad.bind (update' (\<lambda>s::nat. s+1))
     (\<lambda>_. get' id) 3 4 4"
  by (auto simp: StateRelMonad.bind_def update'_def update_def get'_def get_def)

lemma recursion_has_first_finite_iterate:
  "program_Rec (\<lambda>_. StateRelMonad.ret (7::nat)) (s::bool) 7 s"
  unfolding program_Rec_iff
  by (rule exI[where x=1]) (simp add: StateRelMonad.ret_def)

lemma list_iter_preserves_source_order:
  "list_iter (\<lambda>x acc. StateRelMonad.ret (acc @ [x])) [(1::nat),2,3] [] () [1,2,3] ()"
  by (simp only: list_iter.simps bind_ret_left; simp add: StateRelMonad.ret_def)

lemma continue_and_break_keep_different_results:
  "continue (3::nat) () (by_continue 3 :: (nat,bool) CntOrBrk) () \<and>
   break True () (by_break True :: (nat,bool) CntOrBrk) ()"
  by (simp add: continue_def break_def StateRelMonad.ret_def)

end
