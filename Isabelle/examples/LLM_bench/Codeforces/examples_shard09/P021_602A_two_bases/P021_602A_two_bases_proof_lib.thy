theory P021_602A_two_bases_proof_lib imports P021_602A_two_bases_goal begin

lemma bounds__numeral:
  fixes b n i v d :: int
  assumes "i < n" "n <= 10" "0 <= i"
    "2 <= b" "b <= 40" "0 <= v" "v <= zpow 40 i - 1"
    "0 <= d" "d < b"
  shows "v * b + d <= 9223372036854775807 \<and>
    -9223372036854775808 <= v * b + d \<and>
    v * b <= 9223372036854775807 \<and>
    -9223372036854775808 <= v * b"
proof -
  have step: "v * b + d <= zpow 40 (i + 1) - 1"
    using assms by (intro pow40_successor_bound__numeral_arithmetic; linarith)
  have cap: "zpow 40 (i + 1) - 1 <= 9223372036854775807"
    using assms by (intro pow40_int64_bound__numeral_arithmetic; linarith)
  have pos: "0 <= v * b"
    using assms by (intro mult_nonneg_nonneg; linarith)
  show ?thesis using assms step cap pos by linarith
qed

(* Original complete propositions and proofs retained after split retirement. *)
context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P021_602A_two_bases_goal.P021_602A_two_bases_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma legacy_numeral_value_entail_wit_1_split_goal_3__named_migration: "(\<forall> (digits::(int list)) (n_pre::int) (b_pre::int).
      ((1 <= n_pre) \<longrightarrow>
      (n_pre <= 10) \<longrightarrow>
      (2 <= b_pre) \<longrightarrow>
      (b_pre <= 40) \<longrightarrow>
      (n_pre = (Zlength digits)) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < n_pre)) \<longrightarrow> ((0 <= (Znth k_2 digits 0)) & ((Znth k_2 digits 0) < b_pre)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b_pre))))))"
  by blast


lemma legacy_solver_partial_solve_wit_1_pure_split_goal_1__named_migration: "(\<forall> (y_digits::(int list)) (x_digits::(int list)) (bx_pre::int) (basey_pre::int) (x_pre::int) (n_pre::int) (y_pre::int) (m_pre::int).
      ((m_pre <= INT_MAX) \<longrightarrow>
      (n_pre <= INT_MAX) \<longrightarrow>
      (basey_pre <= INT_MAX) \<longrightarrow>
      (bx_pre <= INT_MAX) \<longrightarrow>
      (m_pre >= INT_MIN) \<longrightarrow>
      (n_pre >= INT_MIN) \<longrightarrow>
      (basey_pre >= INT_MIN) \<longrightarrow>
      (bx_pre >= INT_MIN) \<longrightarrow>
      (1 <= n_pre) \<longrightarrow>
      (n_pre <= 10) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 10) \<longrightarrow>
      (2 <= bx_pre) \<longrightarrow>
      (bx_pre <= 40) \<longrightarrow>
      (2 <= basey_pre) \<longrightarrow>
      (basey_pre <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx_pre)))) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < m_pre)) \<longrightarrow> ((0 <= (Znth i_2 y_digits 0)) & ((Znth i_2 y_digits 0) < basey_pre)))) \<longrightarrow>
      (Pre bx_pre basey_pre x_digits y_digits) \<longrightarrow>
      (n_pre = (Zlength x_digits)) \<longrightarrow>
      (m_pre = (Zlength y_digits)) \<longrightarrow>
      ((  (undef_store_int64 &(''vx''))
  ** (&(''bx'') # INT |-> bx_pre)
  ** (&(''basey'') # INT |-> basey_pre)
  ** (&(''x'') # PTR |-> x_pre)
  ** (&(''n'') # INT |-> n_pre)
  ** (&(''y'') # PTR |-> y_pre)
  ** (&(''m'') # INT |-> m_pre)
  ** (IntArray.full x_pre n_pre x_digits)
  ** (IntArray.full y_pre m_pre y_digits)) |-- (  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> ((0 <= (Znth k x_digits 0)) & ((Znth k x_digits 0) < bx_pre))))\<rceil>\<^sub>p))))"
  apply (intro allI impI)
  subgoal premises prems
    using prems
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
    by blast
  done


lemma legacy_solver_partial_solve_wit_2_pure_split_goal_1__named_migration: "(\<forall> (y_digits::(int list)) (x_digits::(int list)) (bx_pre::int) (basey_pre::int) (x_pre::int) (n_pre::int) (y_pre::int) (m_pre::int) (retval::int).
      ((retval <= INT64_MAX) \<longrightarrow>
      (retval >= INT64_MIN) \<longrightarrow>
      (m_pre <= INT_MAX) \<longrightarrow>
      (n_pre <= INT_MAX) \<longrightarrow>
      (basey_pre <= INT_MAX) \<longrightarrow>
      (bx_pre <= INT_MAX) \<longrightarrow>
      (m_pre >= INT_MIN) \<longrightarrow>
      (n_pre >= INT_MIN) \<longrightarrow>
      (basey_pre >= INT_MIN) \<longrightarrow>
      (bx_pre >= INT_MIN) \<longrightarrow>
      (retval = (numeral bx_pre x_digits :: int)) \<longrightarrow>
      (1 <= n_pre) \<longrightarrow>
      (n_pre <= 10) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 10) \<longrightarrow>
      (2 <= bx_pre) \<longrightarrow>
      (bx_pre <= 40) \<longrightarrow>
      (2 <= basey_pre) \<longrightarrow>
      (basey_pre <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx_pre)))) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < m_pre)) \<longrightarrow> ((0 <= (Znth i_2 y_digits 0)) & ((Znth i_2 y_digits 0) < basey_pre)))) \<longrightarrow>
      (Pre bx_pre basey_pre x_digits y_digits) \<longrightarrow>
      (n_pre = (Zlength x_digits)) \<longrightarrow>
      (m_pre = (Zlength y_digits)) \<longrightarrow>
      ((  (undef_store_int64 &(''vy''))
  ** (IntArray.full x_pre n_pre x_digits)
  ** (store_int64 &(''vx'') retval)
  ** (&(''bx'') # INT |-> bx_pre)
  ** (&(''basey'') # INT |-> basey_pre)
  ** (&(''x'') # PTR |-> x_pre)
  ** (&(''n'') # INT |-> n_pre)
  ** (&(''y'') # PTR |-> y_pre)
  ** (&(''m'') # INT |-> m_pre)
  ** (IntArray.full y_pre m_pre y_digits)) |-- (  \<lceil>(\<forall> k::int. (((0 <= k) & (k < m_pre)) \<longrightarrow> ((0 <= (Znth k y_digits 0)) & ((Znth k y_digits 0) < basey_pre))))\<rceil>\<^sub>p))))"
  apply (intro allI impI)
  subgoal premises prems
    using prems
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
    by blast
  done


lemma legacy_solver_partial_solve_wit_1_pure__named_migration: "(
(\<forall> (y_digits::(int list)) (x_digits::(int list)) (bx_pre::int) (basey_pre::int) (x_pre::int) (n_pre::int) (y_pre::int) (m_pre::int).
      ((1 <= n_pre) \<longrightarrow>
      (n_pre <= 10) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 10) \<longrightarrow>
      (2 <= bx_pre) \<longrightarrow>
      (bx_pre <= 40) \<longrightarrow>
      (2 <= basey_pre) \<longrightarrow>
      (basey_pre <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx_pre)))) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < m_pre)) \<longrightarrow> ((0 <= (Znth i_2 y_digits 0)) & ((Znth i_2 y_digits 0) < basey_pre)))) \<longrightarrow>
      (Pre bx_pre basey_pre x_digits y_digits) \<longrightarrow>
      (n_pre = (Zlength x_digits)) \<longrightarrow>
      (m_pre = (Zlength y_digits)) \<longrightarrow>
      ((  (undef_store_int64 &(''vx''))
  ** (&(''bx'') # INT |-> bx_pre)
  ** (&(''basey'') # INT |-> basey_pre)
  ** (&(''x'') # PTR |-> x_pre)
  ** (&(''n'') # INT |-> n_pre)
  ** (&(''y'') # PTR |-> y_pre)
  ** (&(''m'') # INT |-> m_pre)
  ** (IntArray.full x_pre n_pre x_digits)
  ** (IntArray.full y_pre m_pre y_digits)) |-- (  \<lceil>(1 <= n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre <= 10)\<rceil>\<^sub>p &&
  \<lceil>(2 <= bx_pre)\<rceil>\<^sub>p &&
  \<lceil>(bx_pre <= 40)\<rceil>\<^sub>p &&
  \<lceil>(n_pre = (Zlength x_digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> ((0 <= (Znth k x_digits 0)) & ((Znth k x_digits 0) < bx_pre))))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (y_digits::(int list)) (x_digits::(int list)) (bx_pre::int) (basey_pre::int) (x_pre::int) (n_pre::int) (y_pre::int) (m_pre::int).
      ((m_pre <= INT_MAX) \<longrightarrow>
      (n_pre <= INT_MAX) \<longrightarrow>
      (basey_pre <= INT_MAX) \<longrightarrow>
      (bx_pre <= INT_MAX) \<longrightarrow>
      (m_pre >= INT_MIN) \<longrightarrow>
      (n_pre >= INT_MIN) \<longrightarrow>
      (basey_pre >= INT_MIN) \<longrightarrow>
      (bx_pre >= INT_MIN) \<longrightarrow>
      (1 <= n_pre) \<longrightarrow>
      (n_pre <= 10) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 10) \<longrightarrow>
      (2 <= bx_pre) \<longrightarrow>
      (bx_pre <= 40) \<longrightarrow>
      (2 <= basey_pre) \<longrightarrow>
      (basey_pre <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx_pre)))) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < m_pre)) \<longrightarrow> ((0 <= (Znth i_2 y_digits 0)) & ((Znth i_2 y_digits 0) < basey_pre)))) \<longrightarrow>
      (Pre bx_pre basey_pre x_digits y_digits) \<longrightarrow>
      (n_pre = (Zlength x_digits)) \<longrightarrow>
      (m_pre = (Zlength y_digits)) \<longrightarrow>
      ((  (undef_store_int64 &(''vx''))
  ** (&(''bx'') # INT |-> bx_pre)
  ** (&(''basey'') # INT |-> basey_pre)
  ** (&(''x'') # PTR |-> x_pre)
  ** (&(''n'') # INT |-> n_pre)
  ** (&(''y'') # PTR |-> y_pre)
  ** (&(''m'') # INT |-> m_pre)
  ** (IntArray.full x_pre n_pre x_digits)
  ** (IntArray.full y_pre m_pre y_digits)) |-- (  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> ((0 <= (Znth k x_digits 0)) & ((Znth k x_digits 0) < bx_pre))))\<rceil>\<^sub>p)))))"
  apply (rule disjI2)
  apply (rule legacy_solver_partial_solve_wit_1_pure_split_goal_1__named_migration)
  done


lemma legacy_solver_partial_solve_wit_2_pure__named_migration: "(
(\<forall> (y_digits::(int list)) (x_digits::(int list)) (bx_pre::int) (basey_pre::int) (x_pre::int) (n_pre::int) (y_pre::int) (m_pre::int) (retval::int).
      ((retval = (numeral bx_pre x_digits :: int)) \<longrightarrow>
      (1 <= n_pre) \<longrightarrow>
      (n_pre <= 10) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 10) \<longrightarrow>
      (2 <= bx_pre) \<longrightarrow>
      (bx_pre <= 40) \<longrightarrow>
      (2 <= basey_pre) \<longrightarrow>
      (basey_pre <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx_pre)))) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < m_pre)) \<longrightarrow> ((0 <= (Znth i_2 y_digits 0)) & ((Znth i_2 y_digits 0) < basey_pre)))) \<longrightarrow>
      (Pre bx_pre basey_pre x_digits y_digits) \<longrightarrow>
      (n_pre = (Zlength x_digits)) \<longrightarrow>
      (m_pre = (Zlength y_digits)) \<longrightarrow>
      ((  (undef_store_int64 &(''vy''))
  ** (IntArray.full x_pre n_pre x_digits)
  ** (store_int64 &(''vx'') retval)
  ** (&(''bx'') # INT |-> bx_pre)
  ** (&(''basey'') # INT |-> basey_pre)
  ** (&(''x'') # PTR |-> x_pre)
  ** (&(''n'') # INT |-> n_pre)
  ** (&(''y'') # PTR |-> y_pre)
  ** (&(''m'') # INT |-> m_pre)
  ** (IntArray.full y_pre m_pre y_digits)) |-- (  \<lceil>(1 <= m_pre)\<rceil>\<^sub>p &&
  \<lceil>(m_pre <= 10)\<rceil>\<^sub>p &&
  \<lceil>(2 <= basey_pre)\<rceil>\<^sub>p &&
  \<lceil>(basey_pre <= 40)\<rceil>\<^sub>p &&
  \<lceil>(m_pre = (Zlength y_digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < m_pre)) \<longrightarrow> ((0 <= (Znth k y_digits 0)) & ((Znth k y_digits 0) < basey_pre))))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (y_digits::(int list)) (x_digits::(int list)) (bx_pre::int) (basey_pre::int) (x_pre::int) (n_pre::int) (y_pre::int) (m_pre::int) (retval::int).
      ((retval <= INT64_MAX) \<longrightarrow>
      (retval >= INT64_MIN) \<longrightarrow>
      (m_pre <= INT_MAX) \<longrightarrow>
      (n_pre <= INT_MAX) \<longrightarrow>
      (basey_pre <= INT_MAX) \<longrightarrow>
      (bx_pre <= INT_MAX) \<longrightarrow>
      (m_pre >= INT_MIN) \<longrightarrow>
      (n_pre >= INT_MIN) \<longrightarrow>
      (basey_pre >= INT_MIN) \<longrightarrow>
      (bx_pre >= INT_MIN) \<longrightarrow>
      (retval = (numeral bx_pre x_digits :: int)) \<longrightarrow>
      (1 <= n_pre) \<longrightarrow>
      (n_pre <= 10) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 10) \<longrightarrow>
      (2 <= bx_pre) \<longrightarrow>
      (bx_pre <= 40) \<longrightarrow>
      (2 <= basey_pre) \<longrightarrow>
      (basey_pre <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx_pre)))) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < m_pre)) \<longrightarrow> ((0 <= (Znth i_2 y_digits 0)) & ((Znth i_2 y_digits 0) < basey_pre)))) \<longrightarrow>
      (Pre bx_pre basey_pre x_digits y_digits) \<longrightarrow>
      (n_pre = (Zlength x_digits)) \<longrightarrow>
      (m_pre = (Zlength y_digits)) \<longrightarrow>
      ((  (undef_store_int64 &(''vy''))
  ** (IntArray.full x_pre n_pre x_digits)
  ** (store_int64 &(''vx'') retval)
  ** (&(''bx'') # INT |-> bx_pre)
  ** (&(''basey'') # INT |-> basey_pre)
  ** (&(''x'') # PTR |-> x_pre)
  ** (&(''n'') # INT |-> n_pre)
  ** (&(''y'') # PTR |-> y_pre)
  ** (&(''m'') # INT |-> m_pre)
  ** (IntArray.full y_pre m_pre y_digits)) |-- (  \<lceil>(\<forall> k::int. (((0 <= k) & (k < m_pre)) \<longrightarrow> ((0 <= (Znth k y_digits 0)) & ((Znth k y_digits 0) < basey_pre))))\<rceil>\<^sub>p)))))"
  apply (rule disjI2)
  apply (rule legacy_solver_partial_solve_wit_2_pure_split_goal_1__named_migration)
  done

end

end
