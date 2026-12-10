theory Printer_Indexed_Values
  imports SimpleC_SL.CommonAssertion
begin

definition qcp_guard_all :: "bool \<Rightarrow> 'm set \<Rightarrow> 'm set" where
  "qcp_guard_all valid P = (if valid then P else UNIV)"

definition qcp_guard_ex :: "bool \<Rightarrow> 'm set \<Rightarrow> 'm set" where
  "qcp_guard_ex valid P = (if valid then P else {})"

lemma qcp_guard_all_member [simp]:
  "st \<in> qcp_guard_all valid P \<longleftrightarrow> (valid \<longrightarrow> st \<in> P)"
  by (simp add: qcp_guard_all_def)

lemma qcp_guard_ex_member [simp]:
  "st \<in> qcp_guard_ex valid P \<longleftrightarrow> (valid \<and> st \<in> P)"
  by (simp add: qcp_guard_ex_def)

lemma qcp_family_all:
  "{st. \<forall>x. st \<in> qcp_guard_all (valid x) (P x)} =
    {st. \<forall>x. valid x \<longrightarrow> st \<in> P x}"
  by auto

lemma qcp_family_ex:
  "{st. \<exists>x. st \<in> qcp_guard_ex (valid x) (P x)} =
    {st. \<exists>x. valid x \<and> st \<in> P x}"
  by auto

lemma qcp_family_equality_on_normalized:
  assumes "\<And>x. \<not> valid x \<Longrightarrow> f x = outside"
    "\<And>x. \<not> valid x \<Longrightarrow> g x = outside"
  shows "f = g \<longleftrightarrow> (\<forall>x. valid x \<longrightarrow> f x = g x)"
  using assms by (auto intro!: ext; metis)

definition qcp_normalize_function :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "qcp_normalize_function valid f x = (if valid x then f x else undefined)"

lemma qcp_normalize_function_apply:
  "valid x \<Longrightarrow> qcp_normalize_function valid f x = f x"
  by (simp add: qcp_normalize_function_def)

lemma qcp_normalize_function_idempotent:
  "qcp_normalize_function valid (qcp_normalize_function valid f) = qcp_normalize_function valid f"
  by (rule ext) (simp add: qcp_normalize_function_def)

lemma qcp_normalize_function_valid:
  assumes "\<And>x. valid x \<Longrightarrow> range_valid (f x)"
  shows "\<forall>x. (valid x \<longrightarrow> range_valid (qcp_normalize_function valid f x)) \<and>
    (\<not> valid x \<longrightarrow> qcp_normalize_function valid f x = undefined)"
  using assms by (simp add: qcp_normalize_function_def)

lemma qcp_normalize_function_equality:
  "qcp_normalize_function valid f = qcp_normalize_function valid g \<longleftrightarrow>
    (\<forall>x. valid x \<longrightarrow> f x = g x)"
  by (auto simp: qcp_normalize_function_def fun_eq_iff)

end
