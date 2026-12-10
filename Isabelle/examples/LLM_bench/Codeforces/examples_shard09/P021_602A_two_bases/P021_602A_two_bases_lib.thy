theory P021_602A_two_bases_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "ListLib.Length"
begin

definition numeral :: "int \<Rightarrow> int list \<Rightarrow> int" where
  "numeral base digits = foldl (\<lambda>acc d. acc * base + d) 0 digits"

definition Pre :: "int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "Pre bx basey x y \<longleftrightarrow>
    bx \<noteq> basey \<and> Znth 0 x 0 \<noteq> 0 \<and> Znth 0 y 0 \<noteq> 0"

definition Spec :: "int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec bx basey x y out \<longleftrightarrow>
    (out = 60 \<and> numeral bx x < numeral basey y) \<or>
    (out = 62 \<and> numeral bx x > numeral basey y) \<or>
    (out = 61 \<and> numeral bx x = numeral basey y)"

lemma numeral_sublist_succ__numeral_arithmetic:
  fixes b i :: int and digits :: "int list"
  assumes "0 \<le> i \<and> i < Zlength digits"
  shows "numeral b (sublist 0 (i + 1) digits) =
    numeral b (sublist 0 i digits) * b + Znth i digits 0"
proof -
  have split: "sublist 0 (i + 1) digits =
    sublist 0 i digits @ sublist i (i + 1) digits"
    using assms by (intro sublist_split; linarith)
  have single: "sublist i (i + 1) digits = [Znth i digits 0]"
    using assms by (intro sublist_single; linarith)
  show ?thesis by (simp add: numeral_def split single foldl_append)
qed

lemma pow40_successor_bound__numeral_arithmetic:
  fixes i v b d :: int
  assumes "0 \<le> i" "0 \<le> v \<and> v \<le> zpow 40 i - 1"
    "2 \<le> b \<and> b \<le> 40" "0 \<le> d \<and> d < b"
  shows "v * b + d \<le> zpow 40 (i + 1) - 1"
proof -
  have step: "zpow 40 (i + 1) = zpow 40 i * 40"
    using assms(1) by (simp add: zpow_def nat_add_distrib power_Suc)
  have vb: "v * b \<le> v * 40"
    using assms by (intro mult_left_mono; linarith)
  have vp: "v * 40 \<le> (zpow 40 i - 1) * 40"
    using assms by (intro mult_right_mono; linarith)
  show ?thesis using assms vb vp step by linarith
qed

lemma pow40_int64_bound__numeral_arithmetic:
  fixes i :: int
  assumes "0 \<le> i \<and> i \<le> 9"
  shows "zpow 40 (i + 1) - 1 \<le> 9223372036854775807"
proof -
  have exponent: "nat (i + 1) \<le> 10" using assms by linarith
  have bound: "(40::int) ^ nat (i + 1) \<le> 40 ^ (10::nat)"
    using exponent by (intro power_increasing; simp)
  show ?thesis using assms bound by (simp add: zpow_def; linarith)
qed

lemma numeral_sublist_full__numeral_endpoints:
  fixes b :: int and digits :: "int list"
  shows "numeral b (sublist 0 (Zlength digits) digits) = numeral b digits"
  by (simp add: sublist_self)

end
