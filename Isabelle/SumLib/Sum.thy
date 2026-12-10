theory Sum
  imports AUXLib.ListLib
begin

definition prop_dec :: "bool \<Rightarrow> bool" where
  "prop_dec P = P"

lemma prop_dec_valid: "if prop_dec P then P else \<not> P"
  by (simp add: prop_dec_def)

locale Finite_Operations =
  fixes enum :: "'a list"

locale Finite = Finite_Operations enum
  for P :: "'a \<Rightarrow> bool" and enum :: "'a list" +
  assumes enum_ok: "\<And>x. P x \<longleftrightarrow> x \<in> set enum"
    and enum_nodup: "distinct enum"

context Finite_Operations
begin

definition sum :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> int) \<Rightarrow> int" where
  "sum P f = foldr (\<lambda>x acc. f x + acc) enum 0"

lemma sum_list_equation: "sum P f = sum_list (map f enum)"
  unfolding sum_def by (induction enum) simp_all

end

lemma NoDup_filter_bool:
  "distinct xs \<Longrightarrow> distinct (filter p xs)"
  by simp

context Finite
begin

lemma sum_ext:
  "(\<And>x. P x \<Longrightarrow> f x = g x) \<Longrightarrow> sum P f = sum P g"
  unfolding sum_list_equation using enum_ok by (intro arg_cong[where f=sum_list] map_cong) auto

lemma sum_zero: "sum P (\<lambda>_. 0) = 0"
  by (simp add: sum_list_equation)

lemma sum_factor_l: "sum P (\<lambda>x. c * f x) = c * sum P f"
  by (simp add: sum_list_equation sum_list_const_mult)

lemma sum_factor_r: "sum P (\<lambda>x. f x * c) = sum P f * c"
  by (simp add: sum_list_equation sum_list_mult_const)

lemma sum_add: "sum P (\<lambda>x. f x + g x) = sum P f + sum P g"
  by (simp add: sum_list_equation sum_list_addf)

lemma sum_opp: "sum P (\<lambda>x. - f x) = - sum P f"
  unfolding sum_def by (induction enum) simp_all

lemma sum_sub: "sum P (\<lambda>x. f x - g x) = sum P f - sum P g"
  by (simp add: sum_list_equation sum_list_subtractf)

lemma sum_nonneg:
  assumes H: "\<And>x. P x \<Longrightarrow> 0 \<le> f x"
  shows "0 \<le> sum P f"
  unfolding sum_list_equation
proof (rule sum_list_nonneg)
  fix y assume "y \<in> set (map f enum)"
  then obtain x where "x \<in> set enum" "y = f x" by auto
  then show "0 \<le> y" using H enum_ok by blast
qed

lemma sum_le:
  "(\<And>x. P x \<Longrightarrow> f x \<le> g x) \<Longrightarrow> sum P f \<le> sum P g"
  unfolding sum_list_equation using enum_ok by (intro sum_list_mono) auto

lemma sum_nonneg_eq_zero_elim:
  "(\<And>x. P x \<Longrightarrow> 0 \<le> f x) \<Longrightarrow>
    sum P f = 0 \<Longrightarrow> P x \<Longrightarrow> f x = 0"
  unfolding sum_list_equation
  using enum_ok sum_list_nonneg_eq_0_iff[of "map f enum"]
  by (auto simp: list_all_iff)

lemma set_sum_equation: "sum P f = Groups_Big.sum f {x. P x}"
proof -
  have S: "{x. P x} = set enum" using enum_ok by auto
  show ?thesis unfolding S sum_list_equation
    by (rule sum_list_distinct_conv_sum_set[OF enum_nodup])
qed

lemma finite_carrier: "finite {x. P x}"
proof -
  have "{x. P x} = set enum" using enum_ok by auto
  then show ?thesis by simp
qed

end

end
