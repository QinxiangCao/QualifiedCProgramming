theory MonadErrSafety_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

lemma error_safeexec_chooses_an_initial_state:
  "monadesafe_lib.safeExec (\<lambda>_::nat. True)
    (\<lparr>MonadErr.M.nrm = (\<lambda>_ (a::bool) _. a), MonadErr.M.err = (\<lambda>s. s=0)\<rparr>)
    (\<lambda>_ _. True)"
  unfolding monadesafe_lib.safeExec_def monadesafe_lib.safe_def MonadErrHoare.weakestpre_def
  by (rule exI[where x=1]) simp

lemma hol_nonempty_state_is_observable:
  "monadesafe_lib.safeExec (\<lambda>_::'s. True)
    (MonadErrBasic.testPure False) (\<lambda>_ _. True)"
  by (simp add: monadesafe_lib.safeExec_def monadesafe_lib.safe_def
      MonadErrHoare.weakestpre_def MonadErrBasic.testPure_def)

lemma chosen_safe_state_does_not_make_all_states_safe:
  "\<not> MonadErrHoare.Hoare (\<lambda>_::nat. True)
    (\<lparr>MonadErr.M.nrm = (\<lambda>_ (a::bool) _. a), MonadErr.M.err = (\<lambda>s. s=0)\<rparr>)
    (\<lambda>_ _. True)"
  by (simp add: MonadErrHoare.Hoare_def)

lemma angelic_execution_does_not_exclude_errors:
  "MonadErrHoare.valid_angelic_triple (\<lambda>_::nat. True)
    (\<lparr>MonadErr.M.nrm = (\<lambda>_ (a::bool) _. a), MonadErr.M.err = (\<lambda>_. True)\<rparr>)
    (\<lambda>_ _. True)"
  by (auto simp: MonadErrHoare.valid_angelic_triple_def)

lemma error_safeexec_excludes_errors_at_its_witness:
  "\<not> monadesafe_lib.safeExec (\<lambda>_::nat. True)
    (\<lparr>MonadErr.M.nrm = (\<lambda>_ (a::bool) _. a), MonadErr.M.err = (\<lambda>_. True)\<rparr>)
    (\<lambda>_ _. True)"
  by (simp add: monadesafe_lib.safeExec_def monadesafe_lib.safe_def MonadErrHoare.weakestpre_def)

lemma empty_specification_fibre_is_vacuous:
  "MonadErrHoare.monad_sat_funcspec m (MonadErrHoare.mk_mfs {} pre post)"
  by (simp add: MonadErrHoare.monad_sat_funcspec_def MonadErrHoare.mk_mfs_def)

lemma mixed_local_values_in_one_ordered_list:
  "list_all (MonadErrHoare.monad_sat_funcspec (\<lambda>_::unit. MonadErr.ret (0::nat)))
    [MonadErrHoare.mk_mfs (range (Inl::nat \<Rightarrow> nat+bool))
       (\<lambda>_ _ (_::int). True) (\<lambda>_ _ a _. a=0),
     MonadErrHoare.mk_mfs (range (Inr::bool \<Rightarrow> nat+bool))
       (\<lambda>_ _ _. True) (\<lambda>_ _ a _. a=0)]"
  by (simp add: MonadErrHoare.monad_sat_funcspec_def MonadErrHoare.mk_mfs_def
      MonadErrHoare.Hoare_def MonadErr.ret_def)

lemma both_monads_import_with_independent_semantics:
  "StateRelHoare.Hoare (\<lambda>_::int. True) (StateRelMonad.ret (0::nat)) (\<lambda>a _. a=0)
    \<and> MonadErrHoare.Hoare (\<lambda>_::int. True) (MonadErr.ret (0::nat)) (\<lambda>a _. a=0)"
  by (simp add: StateRelHoare.Hoare_def StateRelMonad.ret_def
      MonadErrHoare.Hoare_def MonadErr.ret_def)

lemma error_normalization_includes_right_unit:
  "Monad.bind MonadErrBasic.state_rel_monad c (Monad.ret MonadErrBasic.state_rel_monad) = c"
  apply MonadErrBasic.prog_nf
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if Thm.nprems_of st = 1 andalso
      Thm.term_of (Thm.cprem_of st 1) aconv @{prop "c = c"}
    then all_tac st else error "error prog_nf must retain its reflexive result"\<close>)
  by (rule refl)

ML \<open>val state_nf_before = Unsynchronized.ref (NONE : term option)\<close>

lemma state_normalization_does_not_add_error_right_unit:
  "Monad.bind StateRelBasic.state_rel_monad c (Monad.ret StateRelBasic.state_rel_monad) = c"
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else (state_nf_before := SOME (Thm.term_of (Thm.cprem_of st 1)); all_tac st)\<close>)
  apply StateRelBasic.prog_nf
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if (case !state_nf_before of NONE => false
      | SOME prior_goal => Thm.term_of (Thm.cprem_of st 1) aconv prior_goal)
    then all_tac st else error "StateRel prog_nf acquired an extra source rule"\<close>)
  by (simp add: StateRelBasic.state_rel_monad_def StateRelMonad.bind_def StateRelMonad.ret_def fun_eq_iff)

lemma state_monad_law_retains_the_reflexive_goal:
  "Monad.bind StateRelBasic.state_rel_monad
    (Monad.ret StateRelBasic.state_rel_monad (0::nat)) (\<lambda>_. c) = c"
  apply StateRelHoare.monad_law
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if Thm.nprems_of st = 1 andalso
      Thm.term_of (Thm.cprem_of st 1) aconv @{prop "c = c"}
    then all_tac st else error "StateRel monad_law changed source residual behavior"\<close>)
  by (rule refl)

lemma error_monad_law_retains_the_reflexive_goal:
  "Monad.bind MonadErrBasic.state_rel_monad c (Monad.ret MonadErrBasic.state_rel_monad) = c"
  apply MonadErrHoare.monad_law
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if Thm.nprems_of st = 1 andalso
      Thm.term_of (Thm.cprem_of st 1) aconv @{prop "c = c"}
    then all_tac st else error "error monad_law changed source residual behavior"\<close>)
  by (rule refl)

lemma error_monad_law_preserves_raw_bind:
  "MonadErr.bind c MonadErr.ret = c"
  apply MonadErrHoare.monad_law
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if Thm.nprems_of st = 1 andalso
      Thm.term_of (Thm.cprem_of st 1) aconv @{prop "MonadErr.bind c MonadErr.ret = c"}
    then all_tac st else error "source monad_law must leave raw bind unchanged"\<close>)
  by (rule MonadErrBasic.bind_ret_r[unfolded MonadErrBasic.program_equiv_is_record_equality])

lemma state_hoare_intros_preserves_local_variable:
  assumes all: "\<And>x. StateRelHoare.Hoare (P x) c Q"
  shows "StateRelHoare.Hoare (\<lambda>s. \<exists>x. P x s) c Q"
  apply StateRelHoare.hoare_intros
  by (rule all)

lemma error_hoare_intros_preserves_local_variable:
  assumes all: "\<And>x. MonadErrHoare.Hoare (P x) c Q"
  shows "MonadErrHoare.Hoare (\<lambda>s. \<exists>x. P x s) c Q"
  apply MonadErrHoare.hoare_intros
  by (rule all)

lemma state_intro_state_preserves_initial_state:
  assumes all: "\<And>s. P s \<Longrightarrow> StateRelHoare.Hoare (\<lambda>t. t=s) c Q"
  shows "StateRelHoare.Hoare P c Q"
  apply StateRelHoare.intro_state
  by (rule all, assumption)

end
