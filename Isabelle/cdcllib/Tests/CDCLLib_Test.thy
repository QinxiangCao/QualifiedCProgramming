theory CDCLLib_Test
  imports CDCLLib.cdcl_shared_lib
begin

lemma integer_variable_identity: "literal_var (Neg (-1)) = -1" by simp

lemma decision_certificates:
  "literal_eq_dec l1 l2 \<longleftrightarrow> l1 = l2"
  "clause_mem_dec l c \<longleftrightarrow> l \<in> set c"
  "clause_var_occurs_dec c x \<longleftrightarrow> (\<exists>l\<in>set c. literal_var l = x)"
  by (simp_all add: literal_eq_dec_def clause_mem_dec_def clause_var_occurs_dec_def)

lemma decision_computation:
  "\<not> literal_eq_dec (Pos 1) (Neg 1)"
  "clause_mem_dec (Neg (-1)) [Pos 0, Neg (-1)]"
  "clause_var_occurs_dec [Neg 3, Pos 3] 3"
  "\<not> clause_var_occurs_dec [] 0"
  by (simp_all add: literal_eq_dec_def clause_mem_dec_def clause_var_occurs_dec_def)

lemma empty_formula_sat: "cnf_sat 0 []"
  unfolding cnf_sat_def cnf_wf_def bounded_valuation_def models_def
  by (auto intro!: exI[where x="\<lambda>_. False"])

lemma empty_clause_unsat: "cnf_unsat 0 [[]]"
  by (simp add: cnf_unsat_def cnf_wf_def models_def clause_satisfied_def)

lemma contradictory_units: "cnf_unsat 1 [[Pos 0], [Neg 0]]"
  by (simp add: cnf_unsat_def cnf_wf_def models_def clause_satisfied_def literal_wf_def var_in_range_def)

lemma range_guards:
  "\<not> cnf_wf 1 [[Pos (-1)]]"
  "\<not> cnf_wf 1 [[Neg 1]]"
  "\<not> cnf_wf (-1) []"
  "cnf_wf 0 []"
  by (simp_all add: cnf_wf_def literal_wf_def var_in_range_def)

lemma bounded_outside:
  "bounded_valuation 0 (\<lambda>_. False)"
  "\<not> bounded_valuation 0 (\<lambda>_. True)"
  by (simp_all add: bounded_valuation_def var_in_range_def)

lemma duplicate_occurrences_counted:
  "clause_true_count (\<lambda>_. Some True) [Pos 0, Pos 0] = 2"
  "clause_unassigned_count (\<lambda>_. None) [Pos 0, Pos 0] = 2"
  "literal_var_count 0 [Pos 0, Neg 0] = 2"
  "literal_true_at_count 0 True [Pos 0, Neg 0] = 1"
  by (simp_all add: eval_partial_literal_def)

lemma opposite_unassigned_not_unit:
  "\<not> clause_unit (\<lambda>_. None) [Pos 0, Neg 0]"
  by (simp add: clause_unit_def eval_partial_literal_def)

lemma empty_clause_is_false:
  "clause_false sigma []" "\<not> clause_unit sigma []"
  by (simp_all add: clause_false_def clause_unit_def)

lemma sign_and_negation:
  "eval_literal (\<lambda>_. False) (Neg 0)"
  "literal_neg (Pos (-2)) = Neg (-2)"
  "eval_partial_literal (\<lambda>_. Some False) (Neg 0) = Some True"
  by (simp_all add: eval_partial_literal_def)

lemma assignment_and_undo:
  "clause_unassigned_count (sat_function_update (\<lambda>_. None) 0 (Some True)) [Pos 0, Neg 0, Pos 1] = 1"
  "clause_true_count (sat_function_update (\<lambda>_. None) 0 (Some True)) [Pos 0, Neg 0, Pos 1] = 1"
  "clear_partial (\<lambda>_. Some True) 0 0 = None"
  "clear_partial (\<lambda>_. Some True) 0 1 = Some True"
  by (simp_all add: sat_function_update_def clear_partial_def eval_partial_literal_def)

lemma positional_defaults:
  "Znth 3 [Pos 1] (Neg 0) = Neg 0"
  "Znth (-1) [Pos 1] (Neg 0) = Pos 1"
  "replace_Znth 0 (Neg 1) [Pos 1] = [Neg 1]"
  "replace_Znth 1 (Neg 1) [Pos 1] = [Pos 1]"
  by (simp_all add: Znth_def replace_Znth_def replace_nth_def)

lemma repeated_variable_not_injective:
  "\<not> clause_var_injective [Pos 0, Neg 0]"
  by (simp add: clause_var_injective_def)

lemma unit_formula_order:
  "cnf_with_units [[Neg 2]] [Pos 0, Neg 1] = [[Neg 2], [Pos 0], [Neg 1]]"
  by (simp add: cnf_with_units_def unit_clause_def)

lemma permutation_representation:
  "rocq_permutation [Pos 0, Neg 1, Pos 0] [Pos 0, Pos 0, Neg 1]"
  "\<not> rocq_permutation [Pos 0, Pos 0] [Pos 0]"
  by (simp_all add: rocq_permutation_iff_mset)

definition ranked_view :: cdcl_view where
  "ranked_view = \<lparr>assignment = (\<lambda>x. if x = 0 then Some True else if x = 1 then Some False else None),
    level_of = (\<lambda>_. Some 0), reason_of = (\<lambda>_. None),
    assignment_rank = (\<lambda>x. Some (if x = 0 then 1 else 0)), installed_clauses = [], current_level = 0\<rparr>"

lemma reason_rank_direction: "reason_valid ranked_view 0 [Pos 0, Pos 1]"
  by (auto simp: reason_valid_def ranked_view_def satisfying_literal_def eval_partial_literal_def)

lemma backjump_preserves_only_lower_levels:
  "restrict_to_level ranked_view (-1) 0 = None"
  "restrict_to_level ranked_view 0 0 = Some True"
  by (simp_all add: restrict_to_level_def ranked_view_def)

definition occurrence :: "nat watch_occurrence" where
  "occurrence = \<lparr>watch_owner = 7, watch_body = [Pos 0, Pos 1], watch_left = Pos 0, watch_right = Pos 1\<rparr>"

lemma one_false_watch_allowed:
  "watch_frontier [occurrence] (\<lambda>l. l = Neg 0)"
  "\<not> watch_frontier [occurrence] (\<lambda>l. l = Neg 0 \<or> l = Neg 1)"
  "watch_occurrence_wf 2 occurrence"
  by (simp_all add: watch_frontier_def occurrence_def watch_occurrence_wf_def
      watch_occurrence_members_def literal_wf_def var_in_range_def)

lemma owner_identity_preserved:
  "watch_owner (occurrence\<lparr>watch_owner := 8\<rparr>) \<noteq> watch_owner occurrence"
  "watch_body (occurrence\<lparr>watch_owner := 8\<rparr>) = watch_body occurrence"
  by (simp_all add: occurrence_def)

lemma illegal_watch_rejected:
  "\<not> watch_occurrence_wf 2 (occurrence\<lparr>watch_left := Pos 2\<rparr>)"
  by (simp add: occurrence_def watch_occurrence_wf_def watch_occurrence_members_def)

lemma frontier_open_close_roundtrip:
  assumes f: "watch_frontier occs Pold"
    and step: "\<And>l. Pnew l \<longleftrightarrow> Pold l \<or> l = focus"
    and checked: "\<And>occ. occ \<in> set occs \<Longrightarrow>
      focus = literal_neg (watch_left occ) \<or> focus = literal_neg (watch_right occ) \<Longrightarrow>
      \<not> (Pnew (literal_neg (watch_left occ)) \<and> Pnew (literal_neg (watch_right occ)))"
  shows "watch_frontier occs Pnew"
  by (rule watch_frontier_close[OF watch_frontier_open[OF f step] checked])

end
