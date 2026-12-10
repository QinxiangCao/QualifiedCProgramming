theory SoftType_Test
  imports Unifysl.Countable_ext
begin

section \<open>Empty and non-uniform carriers\<close>

lemma empty_soft_Pi [simp]: "soft_Pi {} A = UNIV"
  by simp

lemma empty_soft_Sigma [simp]: "soft_Sigma I (\<lambda>_. {}) = {}"
  by simp

lemma soft_equality_ignores_outside:
  "soft_eq_on {0 :: nat} (\<lambda>_. 0 :: nat)
    (\<lambda>n. if n = 0 then 0 else 1)"
  by simp

lemma restricted_relation_ignores_outside:
  "\<not> rel_on {0 :: nat} (\<lambda>_ _. True) 0 1"
  by simp

lemma restricted_join_ignores_outside:
  "\<not> join_on {0 :: nat} (\<lambda>_ _ _. True) 0 0 1"
  by simp

lemma empty_carrier_injection:
  "valid_injection_on ({} :: nat set) {} (\<lambda>_ _. False)"
  by (rule valid_injection_on_empty)

definition mixed_family :: "(nat, nat) type_family" where
  "mixed_family i = (if i = 0 then {7} else {})"

lemma mixed_family_membership:
  "(0, 7) \<in> soft_Sigma UNIV mixed_family"
  "(Suc 0, x) \<notin> soft_Sigma UNIV mixed_family"
  unfolding mixed_family_def by simp_all

section \<open>Fiber-relative dependent injection and countability\<close>

definition mixed_code :: "nat \<Rightarrow> nat Countable" where
  "mixed_code i a n \<longleftrightarrow> a \<in> mixed_family i \<and> n = a"

lemma mixed_code_valid:
  "valid_Countable_on (mixed_family i) (mixed_code i)"
  unfolding valid_Countable_on_def valid_injection_on_def mixed_code_def
  by auto

lemma mixed_sigT_injection_valid:
  "valid_injection_on
    (soft_Sigma UNIV mixed_family)
    (soft_Sigma UNIV (\<lambda>_. UNIV))
    (sigT_injection UNIV mixed_family UNIV mixed_code)"
  apply (rule sigT_injection_valid)
  using mixed_code_valid unfolding valid_Countable_on_def by assumption

lemma mixed_family_countable:
  "valid_Countable_on
    (soft_Sigma UNIV mixed_family)
    (nCountable_Countable mixed_family mixed_code)"
  by (rule nCountable_Countable_valid) (rule mixed_code_valid)

definition nat_identity_countable :: "nat Countable" where
  "nat_identity_countable = FBuild_injection id"

lemma nat_identity_countable_valid:
  "valid_Countable nat_identity_countable"
  unfolding nat_identity_countable_def valid_Countable_def
  by (rule FBuild_injection_valid) (simp add: function_injective_def)

lemma uniform_family_compatibility:
  "valid_Countable
    (nCountable_Countable (\<lambda>_. UNIV) (\<lambda>_. nat_identity_countable))"
  by (rule nCountable_Countable_valid_UNIV) (rule nat_identity_countable_valid)

end
