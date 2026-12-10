theory Printer_Integer
  imports "SimpleC_SL.IntLib"
begin

context includes bit_operations_syntax
begin

abbreviation qcp_land :: "int \<Rightarrow> int \<Rightarrow> int" where
  "qcp_land x y \<equiv> x AND y"
abbreviation qcp_lor :: "int \<Rightarrow> int \<Rightarrow> int" where
  "qcp_lor x y \<equiv> x OR y"
abbreviation qcp_lxor :: "int \<Rightarrow> int \<Rightarrow> int" where
  "qcp_lxor x y \<equiv> x XOR y"
abbreviation qcp_lnot :: "int \<Rightarrow> int" where
  "qcp_lnot x \<equiv> NOT x"

end

definition qcp_not :: "int \<Rightarrow> int" where
  "qcp_not x = (if x = 0 then 1 else 0)"

text \<open>Strategy division follows Rocq Z.div, not the truncating program quotient.
  Its remainder specification uses the sign of the divisor. Strategy Z.rem remains
  a separate truncating operation.\<close>

definition qcp_strategy_div :: "int \<Rightarrow> int \<Rightarrow> int" where
  "qcp_strategy_div a b = a div b"

lemma qcp_strategy_div_zero[simp]: "qcp_strategy_div a 0 = 0"
  by (simp add: qcp_strategy_div_def)

lemma qcp_strategy_div_positive_unique:
  assumes "a = b * q + r" "0 \<le> r" "r < b"
  shows "qcp_strategy_div a b = q"
  unfolding qcp_strategy_div_def by (rule int_div_pos_eq[OF assms])

lemma qcp_strategy_div_negative_unique:
  assumes "a = b * q + r" "r \<le> 0" "b < r"
  shows "qcp_strategy_div a b = q"
  unfolding qcp_strategy_div_def by (rule int_div_neg_eq[OF assms])

lemma qcp_strategy_div_spec:
  "a = b * qcp_strategy_div a b + a mod b"
  "0 < b \<Longrightarrow> 0 \<le> a mod b \<and> a mod b < b"
  "b < 0 \<Longrightarrow> b < a mod b \<and> a mod b \<le> 0"
  by (simp_all add: qcp_strategy_div_def)

lemma qcp_not_zero[simp]: "qcp_not 0 = 1"
  by (simp add: qcp_not_def)

lemma qcp_not_nonzero: "x \<noteq> 0 \<Longrightarrow> qcp_not x = 0"
  by (simp add: qcp_not_def)

definition qcp_shiftl :: "int \<Rightarrow> int \<Rightarrow> int" where
  "qcp_shiftl x n = (if 0 \<le> n then push_bit (nat n) x else drop_bit (nat (-n)) x)"

definition qcp_shiftr :: "int \<Rightarrow> int \<Rightarrow> int" where
  "qcp_shiftr x n = qcp_shiftl x (-n)"

lemma qcp_shiftl_nonnegative:
  "0 \<le> n \<Longrightarrow> qcp_shiftl x n = x * 2 ^ nat n"
  by (simp add: qcp_shiftl_def push_bit_eq_mult)

lemma qcp_shiftl_negative:
  "n < 0 \<Longrightarrow> qcp_shiftl x n = x div 2 ^ nat (-n)"
  by (simp add: qcp_shiftl_def drop_bit_eq_div)

lemma qcp_shiftr_nonnegative:
  "0 \<le> n \<Longrightarrow> qcp_shiftr x n = x div 2 ^ nat n"
  by (cases "n = 0") (simp_all add: qcp_shiftr_def qcp_shiftl_def drop_bit_eq_div)

lemma qcp_shift_reverse:
  "qcp_shiftl x (-n) = qcp_shiftr x n"
  by (simp add: qcp_shiftr_def)

end
