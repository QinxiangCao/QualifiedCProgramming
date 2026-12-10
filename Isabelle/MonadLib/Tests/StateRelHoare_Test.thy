theory StateRelHoare_Test
  imports MonadLib.StateRelMonad
begin

lemma safe_exec_needs_an_initial_state:
  "\<not> safeExec (\<lambda>_::unit. False) (StateRelMonad.ret (3::nat)) (\<lambda>_ _. True)"
  by (simp add: safeExec_def)

lemma partial_correctness_does_not_assert_termination:
  "safeExec (\<lambda>_::unit. True) (\<lambda>_ (_::nat) _. False) (\<lambda>_ _. False)"
  by (simp add: safeExec_def safe_def weakestpre_def)

lemma initial_state_quantifier_is_existential:
  "safeExec (\<lambda>_::bool. True) (get' id) (\<lambda>r _. r) \<and>
   \<not> Hoare (\<lambda>_::bool. True) (get' id) (\<lambda>r _. r)"
  by (auto simp: safeExec_def safe_def weakestpre_def Hoare_def get'_def get_def)

lemma angelic_execution_is_not_demonic_safety:
  "valid_angelic_triple (\<lambda>_::unit. True)
      (choice (StateRelMonad.ret False) (StateRelMonad.ret True)) (\<lambda>r _. r) \<and>
   \<not> safeExec (\<lambda>_::unit. True)
      (choice (StateRelMonad.ret False) (StateRelMonad.ret True)) (\<lambda>r _. r)"
  by (auto simp: valid_angelic_triple_def safeExec_def safe_def weakestpre_def choice_def StateRelMonad.ret_def)

lemma refinement_has_the_source_direction:
  "StateRelMonad.ret False \<le> choice (StateRelMonad.ret False) (StateRelMonad.ret True) \<and>
   safeExec (\<lambda>_::unit. True) (StateRelMonad.ret False) (\<lambda>r _. \<not> r) \<and>
   \<not> safeExec (\<lambda>_::unit. True)
      (choice (StateRelMonad.ret False) (StateRelMonad.ret True)) (\<lambda>r _. \<not> r)"
  by (auto simp: le_fun_def safeExec_def safe_def weakestpre_def choice_def StateRelMonad.ret_def)

definition nat_spec :: "(unit,nat,nat,nat+bool) monad_funcspec" where
  "nat_spec = mk_mfs (range Inl) (\<lambda>a v _. v=Inl a) (\<lambda>a _ r _. r=a)"

definition bool_spec :: "(unit,nat,nat,nat+bool) monad_funcspec" where
  "bool_spec = mk_mfs (range Inr) (\<lambda>_ v _. v=Inr True) (\<lambda>a _ r _. r=a)"

lemma mixed_local_types_in_one_spec_list:
  "list_all (monad_sat_funcspec (\<lambda>a. StateRelMonad.ret a)) [nat_spec,bool_spec]"
  by (simp add: monad_sat_funcspec_def nat_spec_def bool_spec_def mk_mfs_def Hoare_def StateRelMonad.ret_def)

lemma wrong_local_tag_is_not_a_value:
  "Inr False \<notin> mFS_lv nat_spec \<and> Inl 0 \<notin> mFS_lv bool_spec"
  by (auto simp: nat_spec_def bool_spec_def mk_mfs_def)

lemma empty_local_type_is_supported:
  "monad_sat_funcspec m (mk_mfs {} (\<lambda>_ _ _. True) (\<lambda>_ _ _ _. False))"
  by (simp add: monad_sat_funcspec_def mk_mfs_def)

lemma invalid_local_values_are_unobservable:
  fixes c :: "nat \<Rightarrow> (unit,nat) program"
  shows
  "monad_sat_funcspec c
      (mk_mfs (range Inl :: (nat+bool) set) (\<lambda>a v _. v=Inl a) (\<lambda>a _ r _. r=a)) =
   monad_sat_funcspec c
      (mk_mfs (range Inl :: (nat+bool) set)
        (\<lambda>a v _. case v of Inl n \<Rightarrow> n=a | Inr b \<Rightarrow> True)
        (\<lambda>a v r _. case v of Inl n \<Rightarrow> r=a | Inr b \<Rightarrow> False))"
  by (auto simp: monad_sat_funcspec_def mk_mfs_def)

end
