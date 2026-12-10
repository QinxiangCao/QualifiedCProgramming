theory cdcl_shared_lib
  imports sat_shared_lib
begin

record cdcl_view =
  assignment :: partial_valuation
  level_of :: "int \<Rightarrow> int option"
  reason_of :: "int \<Rightarrow> clause option"
  assignment_rank :: "int \<Rightarrow> nat option"
  installed_clauses :: cnf
  current_level :: int

definition reason_valid :: "cdcl_view \<Rightarrow> int \<Rightarrow> clause \<Rightarrow> bool" where
  "reason_valid a x c \<longleftrightarrow> (\<exists>b d rx.
    assignment a x = Some b \<and> level_of a x = Some d \<and> assignment_rank a x = Some rx \<and>
    satisfying_literal x b \<in> set c \<and>
    (\<forall>l\<in>set c. literal_var l \<noteq> x \<longrightarrow>
      eval_partial_literal (assignment a) l = Some False \<and>
      (\<exists>dy ry. level_of a (literal_var l) = Some dy \<and>
        assignment_rank a (literal_var l) = Some ry \<and> dy \<le> d \<and> ry < rx)))"

definition reason_dependency :: "cdcl_view \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "reason_dependency a x y \<longleftrightarrow> (\<exists>c ly. reason_of a x = Some c \<and>
    ly \<in> set c \<and> literal_var ly = y \<and> y \<noteq> x \<and>
    eval_partial_literal (assignment a) ly = Some False)"

definition grounded_at :: "cdcl_view \<Rightarrow> bool" where
  "grounded_at a \<longleftrightarrow> (\<forall>x b. assignment a x = Some b \<longrightarrow>
    (\<exists>d rx. level_of a x = Some d \<and> assignment_rank a x = Some rx \<and>
      (reason_of a x = None \<or> (\<exists>c. reason_of a x = Some c \<and> reason_valid a x c))))"

definition decision_at :: "cdcl_view \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "decision_at a x d \<longleftrightarrow> (\<exists>b. assignment a x = Some b) \<and>
    level_of a x = Some d \<and> reason_of a x = None"

definition closed_levels :: "cdcl_view \<Rightarrow> bool" where
  "closed_levels a \<longleftrightarrow> 0 \<le> current_level a \<and>
    (\<forall>x b d. assignment a x = Some b \<longrightarrow> level_of a x = Some d \<longrightarrow> 0 \<le> d \<and> d \<le> current_level a) \<and>
    (\<forall>d. 0 < d \<and> d \<le> current_level a \<longrightarrow> (\<exists>x. decision_at a x d))"

definition restrict_to_level :: "cdcl_view \<Rightarrow> int \<Rightarrow> partial_valuation" where
  "restrict_to_level a k = (\<lambda>x. case (assignment a x, level_of a x) of
    (Some b, Some d) \<Rightarrow> if d \<le> k then Some b else None | _ \<Rightarrow> None)"

definition stable_view :: "cdcl_view \<Rightarrow> bool" where
  "stable_view a \<longleftrightarrow> grounded_at a \<and> closed_levels a"

definition learned_clause_sound :: "cnf \<Rightarrow> cdcl_view \<Rightarrow> clause \<Rightarrow> bool" where
  "learned_clause_sound F a L \<longleftrightarrow> entails_clause F L \<and> clause_false (assignment a) L"

definition uip_exit_cert :: "cnf \<Rightarrow> cdcl_view \<Rightarrow> clause \<Rightarrow> bool" where
  "uip_exit_cert F a L \<longleftrightarrow> learned_clause_sound F a L \<and> distinct (map literal_var L) \<and>
    (\<exists>l rest. L = l # rest \<and> level_of a (literal_var l) = Some (current_level a) \<and>
      list_all (\<lambda>k. \<exists>dk. level_of a (literal_var k) = Some dk \<and> dk < current_level a) rest)"

definition clause_asserting_after :: "cdcl_view \<Rightarrow> int \<Rightarrow> clause \<Rightarrow> bool" where
  "clause_asserting_after a target L \<longleftrightarrow> clause_true_count (restrict_to_level a target) L = 0 \<and>
    clause_unassigned_count (restrict_to_level a target) L = 1"

definition no_conflict :: "cdcl_view \<Rightarrow> bool" where
  "no_conflict a \<longleftrightarrow> (\<forall>c\<in>set (installed_clauses a). \<not> clause_false (assignment a) c)"

definition no_unit :: "cdcl_view \<Rightarrow> bool" where
  "no_unit a \<longleftrightarrow> (\<forall>c\<in>set (installed_clauses a). \<not> clause_unit (assignment a) c)"

definition database_conflict :: "cdcl_view \<Rightarrow> bool" where
  "database_conflict a \<longleftrightarrow> (\<exists>c\<in>set (installed_clauses a). clause_false (assignment a) c)"

definition reasons_entailed :: "cnf \<Rightarrow> cdcl_view \<Rightarrow> bool" where
  "reasons_entailed F a \<longleftrightarrow> (\<forall>x c. reason_of a x = Some c \<longrightarrow> entails_clause F c)"

definition db_entailed :: "cnf \<Rightarrow> cdcl_view \<Rightarrow> bool" where
  "db_entailed F a \<longleftrightarrow> (\<forall>c\<in>set (installed_clauses a). entails_clause F c)"

definition reasons_var_injective :: "cdcl_view \<Rightarrow> bool" where
  "reasons_var_injective a \<longleftrightarrow> (\<forall>x c. reason_of a x = Some c \<longrightarrow> clause_var_injective c)"

definition assigns_one :: "cdcl_view \<Rightarrow> cdcl_view \<Rightarrow> int \<Rightarrow> bool \<Rightarrow> int \<Rightarrow> clause option \<Rightarrow> bool" where
  "assigns_one old new x b d reason \<longleftrightarrow>
    assignment old x = None \<and> assignment new x = Some b \<and> level_of new x = Some d \<and>
    reason_of new x = reason \<and>
    (\<exists>rx. assignment_rank new x = Some rx \<and> (\<forall>y. reason_dependency new x y \<longrightarrow>
      (\<exists>ry. assignment_rank new y = Some ry \<and> ry < rx))) \<and>
    (\<forall>y. y \<noteq> x \<longrightarrow> assignment new y = assignment old y \<and>
      level_of new y = level_of old y \<and> reason_of new y = reason_of old y \<and>
      assignment_rank new y = assignment_rank old y) \<and> installed_clauses new = installed_clauses old"

definition restrict_above_level :: "cdcl_view \<Rightarrow> cdcl_view \<Rightarrow> int \<Rightarrow> bool" where
  "restrict_above_level old new target \<longleftrightarrow> current_level new = target \<and>
    installed_clauses new = installed_clauses old \<and>
    (\<forall>x. case level_of old x of Some d \<Rightarrow>
      (if d \<le> target then assignment new x = assignment old x \<and> level_of new x = level_of old x \<and>
        reason_of new x = reason_of old x \<and> assignment_rank new x = assignment_rank old x
      else assignment new x = None \<and> level_of new x = None \<and> reason_of new x = None \<and> assignment_rank new x = None)
    | None \<Rightarrow> assignment new x = None \<and> level_of new x = None \<and>
      reason_of new x = None \<and> assignment_rank new x = None)"

lemma stable_search_level_bound:
  assumes n: "0 \<le> n"
    and range: "\<And>x b. assignment a x = Some b \<Longrightarrow> var_in_range n x"
    and closed: "closed_levels a"
  shows "current_level a \<le> n"
proof -
  let ?S = "{x. \<exists>b. assignment a x = Some b}"
  have sub: "?S \<subseteq> {0..<n}" using range by (auto simp: var_in_range_def)
  have fin: "finite ?S" using sub by (rule finite_subset) simp
  have levels: "{1..current_level a} \<subseteq> (\<lambda>x. the (level_of a x)) ` ?S"
  proof
    fix d assume "d \<in> {1..current_level a}"
    then have d: "0 < d \<and> d \<le> current_level a" by auto
    obtain x where dec: "decision_at a x d" using closed d unfolding closed_levels_def by blast
    have mem: "x \<in> ?S" using dec unfolding decision_at_def by auto
    have level: "d = the (level_of a x)" using dec unfolding decision_at_def by auto
    show "d \<in> (\<lambda>x. the (level_of a x)) ` ?S"
      by (rule image_eqI[where x=x]) (rule level, rule mem)
  qed
  have "card {1..current_level a} \<le> card ((\<lambda>x. the (level_of a x)) ` ?S)"
    by (rule card_mono) (use fin levels in auto)
  also have "... \<le> card ?S" using fin by (rule card_image_le)
  also have "... \<le> card {0..<n}" using sub by (intro card_mono) auto
  finally show ?thesis using closed n unfolding closed_levels_def by (simp add: nat_le_iff)
qed

record 'owner watch_occurrence =
  watch_owner :: 'owner
  watch_body :: clause
  watch_left :: literal
  watch_right :: literal

definition watch_occurrence_members :: "'owner watch_occurrence \<Rightarrow> bool" where
  "watch_occurrence_members occ \<longleftrightarrow> watch_left occ \<in> set (watch_body occ) \<and> watch_right occ \<in> set (watch_body occ)"

definition watch_occurrence_wf :: "int \<Rightarrow> 'owner watch_occurrence \<Rightarrow> bool" where
  "watch_occurrence_wf n occ \<longleftrightarrow> list_all (literal_wf n) (watch_body occ) \<and> watch_occurrence_members occ"

definition watch_frontier :: "'owner watch_occurrence list \<Rightarrow> (literal \<Rightarrow> bool) \<Rightarrow> bool" where
  "watch_frontier occs P \<longleftrightarrow> list_all (\<lambda>occ.
    \<not> (P (literal_neg (watch_left occ)) \<and> P (literal_neg (watch_right occ)))) occs"

definition watch_frontier_except :: "'owner watch_occurrence list \<Rightarrow> (literal \<Rightarrow> bool) \<Rightarrow> literal \<Rightarrow> bool" where
  "watch_frontier_except occs P focus \<longleftrightarrow> list_all (\<lambda>occ.
    \<not> (P (literal_neg (watch_left occ)) \<and> P (literal_neg (watch_right occ))) \<or>
    focus = literal_neg (watch_left occ) \<or> focus = literal_neg (watch_right occ)) occs"

lemma watch_frontier_shrink:
  "watch_frontier occs Pold \<Longrightarrow> (\<And>l. Pnew l \<Longrightarrow> Pold l) \<Longrightarrow> watch_frontier occs Pnew"
  unfolding watch_frontier_def list_all_iff by blast

lemma watch_frontier_thin:
  "set kept \<subseteq> set occs \<Longrightarrow> watch_frontier occs P \<Longrightarrow> watch_frontier kept P"
  unfolding watch_frontier_def list_all_iff by blast

definition processed_false_complete :: "int \<Rightarrow> valuation \<Rightarrow> (literal \<Rightarrow> bool) \<Rightarrow> bool" where
  "processed_false_complete n rho P \<longleftrightarrow>
    (\<forall>l. literal_wf n l \<longrightarrow> \<not> eval_literal rho l \<longrightarrow> P (literal_neg l))"

lemma watch_frontier_open:
  "watch_frontier occs Pold \<Longrightarrow> (\<And>l. Pnew l \<longleftrightarrow> Pold l \<or> l = focus) \<Longrightarrow>
    watch_frontier_except occs Pnew focus"
  unfolding watch_frontier_def watch_frontier_except_def list_all_iff by blast

lemma watch_frontier_close:
  "watch_frontier_except occs P focus \<Longrightarrow>
    (\<And>occ. occ \<in> set occs \<Longrightarrow> focus = literal_neg (watch_left occ) \<or> focus = literal_neg (watch_right occ) \<Longrightarrow>
      \<not> (P (literal_neg (watch_left occ)) \<and> P (literal_neg (watch_right occ)))) \<Longrightarrow>
    watch_frontier occs P"
  unfolding watch_frontier_def watch_frontier_except_def list_all_iff by blast

lemma watch_frontier_rollback:
  "watch_frontier_except occs Pnew focus \<Longrightarrow> (\<And>l. Pold l \<Longrightarrow> Pnew l) \<Longrightarrow>
    \<not> Pold focus \<Longrightarrow> watch_frontier occs Pold"
  unfolding watch_frontier_def watch_frontier_except_def list_all_iff by blast

theorem watch_frontier_total_satisfies:
  "list_all (watch_occurrence_wf n) occs \<Longrightarrow> watch_frontier occs P \<Longrightarrow>
    processed_false_complete n rho P \<Longrightarrow>
    list_all (\<lambda>occ. clause_satisfied rho (watch_body occ)) occs"
  unfolding watch_occurrence_wf_def watch_occurrence_members_def watch_frontier_def
    processed_false_complete_def clause_satisfied_def list_all_iff by blast

end
