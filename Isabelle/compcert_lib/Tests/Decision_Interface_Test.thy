theory Decision_Interface_Test
  imports "CompCert_Lib.Integers"
begin

lemma decisions_are_values:
  "(if list_disjoint_dec (=) [1::int,2] [3] then 7 else 9) = (7::nat)"
  "(if list_disjoint_dec (=) [1::int,2] [2] then 7 else 9) = (9::nat)"
  "(if list_norepet_dec (=) [1::int,2] then 7 else 9) = (7::nat)"
  "(if list_norepet_dec (=) [1::int,1] then 7 else 9) = (9::nat)"
  by simp_all

lemma dictionary_is_not_ignored:
  "list_disjoint_dec (\<lambda>_ _. False) [1::int] [1]"
  "\<not> list_disjoint_dec (\<lambda>_ _. True) [1::int] [2]"
  "list_norepet_dec (\<lambda>_ _. False) [1::int,1]"
  "\<not> list_norepet_dec (\<lambda>_ _. True) [1::int,2]"
  by simp_all

lemma empty_inputs:
  "list_disjoint_dec D [] xs"
  "list_disjoint_dec D xs []"
  "list_norepet_dec D []"
  by (induction xs) simp_all

lemma word_decision_is_a_value:
  "(if Int.eq_dec (Int.repr 0) (Int.repr 0) then 1 else 2) = (1::nat)"
  by (simp add: Int.eq_dec_def)

lemma general_branch_payload:
  "sumbool_valid P Q b \<Longrightarrow> proj_sumbool b \<Longrightarrow> P"
  by (rule proj_sumbool_true)

lemma wrong_payload_rejected:
  "\<not> sumbool_valid False True True"
  "\<not> sumbool_valid True False False"
  by (simp_all add: sumbool_valid_def)

lemma both_propositions_can_hold:
  "sumbool_valid True True True \<and> sumbool_valid True True False"
  by (simp add: sumbool_valid_def)

end
