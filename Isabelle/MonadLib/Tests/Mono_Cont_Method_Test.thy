theory Mono_Cont_Method_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

context SetsFixedpoints_Context
begin
lemma arbitrary_sets_identity:
  "Set_Fixpoint_Operations.mono_cont indexed_union included indexed_union equiv included (\<lambda>x. x)"
  by FixpointLib.mono_cont_auto
lemma arbitrary_sets_cross_constant:
  "Set_Fixpoint_Operations.mono_cont UX RX indexed_union equiv included (\<lambda>_::'x. y)"
  by FixpointLib.mono_cont_auto
lemma wrong_monad_continuity_fails:
  "Set_Fixpoint_Operations.mono_cont indexed_union included indexed_union equiv included (\<lambda>x. x)"
  apply (fails \<open>MonadErrLoop.mono_cont_auto\<close>)
  by FixpointLib.mono_cont_auto
end

context monad_cpo
begin
lemma arbitrary_fp_identity:
  "MonadErr_MonoCont_Operations.mono_cont RA OA RA EA OA (\<lambda>x. x)"
  by MonadErrLoop.mono_cont_auto
lemma arbitrary_fp_cross_constant:
  "MonadErr_MonoCont_Operations.mono_cont RX OX RA EA OA (\<lambda>_::'x. y)"
  by MonadErrLoop.mono_cont_auto
end

lemma state_heterogeneous_bind:
  fixes c :: "'x::complete_boolean_algebra \<Rightarrow> ('s,'a) StateRelMonad.M"
    and f :: "'a \<Rightarrow> ('s,'b) StateRelMonad.M"
  assumes first: "FixpointLib.native_cont c"
  shows "FixpointLib.native_cont (\<lambda>x. Monad.bind StateRelBasic.state_rel_monad (c x) f)"
  by FixpointLib.mono_cont_auto

lemma error_function_input_bind:
  fixes f :: "'a \<Rightarrow> ('s,'b) MonadErr.M"
  assumes first: "MonadErr_MonoCont_Operations.mono_cont (MonadErrLoop.function_order MonadErrBasic.program_order)
    (MonadErrLoop.function_olub MonadErrLoop.oLub_program)
    MonadErrBasic.program_order MonadErrBasic.program_equiv MonadErrLoop.oLub_program c"
  shows "MonadErr_MonoCont_Operations.mono_cont (MonadErrLoop.function_order MonadErrBasic.program_order)
    (MonadErrLoop.function_olub MonadErrLoop.oLub_program)
    MonadErrBasic.program_order MonadErrBasic.program_equiv MonadErrLoop.oLub_program
    (\<lambda>x. Monad.bind MonadErrBasic.state_rel_monad (c x) f)"
  by MonadErrLoop.mono_cont_auto


context SetsFixedpoints_Context
begin
lemma state_rec_left:
  "equiv (SetsFixedpoints_Operations.Rec empty indexed_union (\<lambda>_. y)) y"
  apply FixpointLib.unfold_rec
  by (rule Sets_equiv_refl)
lemma state_rec_right:
  "equiv y (SetsFixedpoints_Operations.Rec empty indexed_union (\<lambda>_. y))"
  apply FixpointLib.unfold_rec
  by (rule Sets_equiv_refl)
lemma state_rec_selected_fact:
  assumes H: "equiv (SetsFixedpoints_Operations.Rec empty indexed_union (\<lambda>_. y)) z"
  shows "equiv y z"
  apply (FixpointLib.unfold_rec in H)
  by (rule H)
lemma state_rec_requires_top_level:
  assumes H: "P (SetsFixedpoints_Operations.Rec empty indexed_union f)"
  shows "P (SetsFixedpoints_Operations.Rec empty indexed_union f)"
  apply (fails \<open>FixpointLib.unfold_rec\<close>)
  by (rule H)
end

context monad_cpo
begin
lemma error_rec_left:
  "PartialOrder_Setoid.Equiv.equiv EA (OmegaFix_Operations.Rec OA BA (\<lambda>_. y)) y"
  apply MonadErrLoop.unfold_rec
  by (rule equivp_reflp[OF eqv])
lemma error_rec_selected_fact:
  assumes H: "PartialOrder_Setoid.Equiv.equiv EA (OmegaFix_Operations.Rec OA BA (\<lambda>_. y)) z"
  shows "PartialOrder_Setoid.Equiv.equiv EA y z"
  apply (MonadErrLoop.unfold_rec in H)
  by (rule H)
end

context state_rel_two_sets
begin
lemma independent_sets_nested_rec:
  assumes H: "Set_Fixpoint_Operations.mono_cont A_indexed_union A_included B_indexed_union B_equiv B_included g"
  shows "Set_Fixpoint_Operations.mono_cont A_indexed_union A_included B_indexed_union B_equiv B_included
    (\<lambda>x. SetsFixedpoints_Operations.Rec B_empty B_indexed_union (\<lambda>_. g x))"
  by FixpointLib.mono_cont_auto
end

lemma state_continuity_case:
  "FixpointLib.native_cont (\<lambda>x::bool. case opt of None \<Rightarrow> x | Some y \<Rightarrow> y)"
  by FixpointLib.mono_cont_auto

lemma default_state_rec_unfold:
  "StateRelBasic.program_Rec (\<lambda>_. c) = c"
  apply FixpointLib.unfold_rec
  by (rule refl)
lemma default_error_rec_unfold:
  "MonadErrBasic.ProgramPO.equiv (MonadErrLoop.program_Rec (\<lambda>_. c)) c"
  apply MonadErrLoop.unfold_rec
  by (simp add: MonadErrBasic.ProgramPO.equiv_def)
lemma default_state_nested_rec:
  fixes c :: "bool \<Rightarrow> (nat,int) StateRelMonad.M"
  assumes "FixpointLib.native_cont c"
  shows "FixpointLib.native_cont (\<lambda>x. StateRelBasic.program_Rec (\<lambda>_. c x))"
  by FixpointLib.mono_cont_auto

lemma default_error_nested_rec:
  assumes H: "MonadErr_MonoCont_Operations.mono_cont (MonadErrLoop.function_order MonadErrBasic.program_order)
    (MonadErrLoop.function_olub MonadErrLoop.oLub_program)
    MonadErrBasic.program_order MonadErrBasic.program_equiv MonadErrLoop.oLub_program c"
  shows "MonadErr_MonoCont_Operations.mono_cont (MonadErrLoop.function_order MonadErrBasic.program_order)
    (MonadErrLoop.function_olub MonadErrLoop.oLub_program)
    MonadErrBasic.program_order MonadErrBasic.program_equiv MonadErrLoop.oLub_program
    (\<lambda>x. MonadErrLoop.program_Rec (\<lambda>_. c x))"
  by MonadErrLoop.mono_cont_auto

end
