theory Axioms_Feq_Test
  imports AUXLib.Feq
begin

interpretation Fibres: soft_dependent_family
  "\<lambda>b::bool. if b then ({0::int}) else {}"
  by unfold_locales

lemma empty_fibre_rejects_dependent_function:
  "\<not> Fibres.dep_fun_wf f"
  by (rule Fibres.empty_fibre_has_no_function[of False]; simp)

interpretation Inhabited_Fibres: soft_dependent_family
  "\<lambda>b::bool. if b then ({0::int,1}) else {2}"
  by unfold_locales

lemma legal_dependent_function_exists:
  "Inhabited_Fibres.dep_fun_wf (\<lambda>b. if b then 0 else 2)"
  by (simp add: Inhabited_Fibres.dep_fun_wf_def)

lemma valid_dependent_extensionality:
  assumes "Inhabited_Fibres.dep_fun_wf f" "Inhabited_Fibres.dep_fun_wf g" "\<And>x. f x = g x"
  shows "f = g"
  using assms by (rule Inhabited_Fibres.functional_extensionality_dependent)

lemma two_fibre_encoding:
  "family_encoding (\<lambda>b::bool. if b then {0::int,1} else {2})
    (\<lambda>b. if b then {10,11} else {22})
    (\<lambda>b x. x + (if b then 10 else 20))
    (\<lambda>b y. y - (if b then 10 else 20))"
  by (auto simp: family_encoding_def)

lemma collapsed_fibre_rejected:
  "\<not> family_encoding (\<lambda>_::bool. {0::int,1}) (\<lambda>_. {0::int})
      (\<lambda>_ _. 0) decode"
  by (auto simp: family_encoding_def)

lemma empty_fibre_cannot_gain_values:
  "\<not> family_encoding (\<lambda>_::bool. {}::int set) (\<lambda>_. {0::int}) encode decode"
  by (auto simp: family_encoding_def)

lemma function_extensionality_contract:
  assumes "\<And>x. f x = g x"
  shows "f = g"
  by (rule functional_extensionality[OF assms])

lemma pointwise_relation_contract:
  "f_eq f g \<longleftrightarrow> f = g"
  by (rule f_eq_iff_eq)

lemma binary_pointwise_contract:
  "f_eq2 f g \<longleftrightarrow> f = g"
  by (auto simp: f_eq2_def intro: ext)

end
