theory P008_1537B_bad_boy_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "MaxMinLib.MaxMin"
begin

definition zpair_fst :: "int \<times> int \<Rightarrow> int" where
  "zpair_fst p = fst p"

definition zpair_snd :: "int \<times> int \<Rightarrow> int" where
  "zpair_snd p = snd p"

definition Manhattan :: "int \<times> int \<Rightarrow> int \<times> int \<Rightarrow> int" where
  "Manhattan p q = abs (fst p - fst q) + abs (snd p - snd q)"

definition RoundTripThroughTwo :: "int \<times> int \<Rightarrow> int \<times> int \<Rightarrow> int \<times> int \<Rightarrow> int" where
  "RoundTripThroughTwo start p q = Manhattan start p + Manhattan p q + Manhattan q start"

definition InRoom :: "int \<Rightarrow> int \<Rightarrow> int \<times> int \<Rightarrow> bool" where
  "InRoom n m p \<longleftrightarrow> 1 \<le> fst p \<and> fst p \<le> n \<and> 1 \<le> snd p \<and> snd p \<le> m"

definition Pre :: "int \<Rightarrow> int \<Rightarrow> int \<times> int \<Rightarrow> bool" where
  "Pre n m start \<longleftrightarrow> (1 \<le> n \<and> n \<le> 1000000000) \<and> (1 \<le> m \<and> m \<le> 1000000000) \<and> InRoom n m start"

definition Spec :: "int \<Rightarrow> int \<Rightarrow> int \<times> int \<Rightarrow> int \<times> int \<Rightarrow> int \<times> int \<Rightarrow> bool" where
  "Spec n m start p q \<longleftrightarrow>
    MaxMin.max_value_of_subset (\<le>)
      (\<lambda>candidate. InRoom n m (fst candidate) \<and> InRoom n m (snd candidate))
      (\<lambda>candidate. RoundTripThroughTwo start (fst candidate) (snd candidate))
      (RoundTripThroughTwo start p q) \<and> InRoom n m p \<and> InRoom n m q"

lemma cycle_span_bound__final_result:
  fixes lo hi s p q :: int
  assumes "lo \<le> s \<and> s \<le> hi" "lo \<le> p \<and> p \<le> hi" "lo \<le> q \<and> q \<le> hi"
  shows "abs (s - p) + abs (p - q) + abs (q - s) \<le> 2 * (hi - lo)"
  using assms by (auto simp: abs_if; linarith)

lemma opposite_corners_spec__final_result:
  fixes n m :: int and start :: "int \<times> int"
  assumes "1 \<le> n" "1 \<le> m" "InRoom n m start"
  shows "Spec n m start (1, 1) (n, m)"
proof -
  obtain sx sy where S: "start = (sx, sy)" by (cases start) auto
  have B: "1 \<le> sx \<and> sx \<le> n" "1 \<le> sy \<and> sy \<le> m"
    using assms unfolding S InRoom_def by auto
  have U: "\<And>p q. InRoom n m p \<Longrightarrow> InRoom n m q \<Longrightarrow>
      RoundTripThroughTwo start p q \<le> RoundTripThroughTwo start (1,1) (n,m)"
  proof -
    fix p q
    assume P: "InRoom n m p" and Q: "InRoom n m q"
    have X: "abs (sx - fst p) + abs (fst p - fst q) + abs (fst q - sx) \<le> 2 * (n - 1)"
      using cycle_span_bound__final_result[of 1 sx n "fst p" "fst q"] B P Q
      unfolding InRoom_def by auto
    have Y: "abs (sy - snd p) + abs (snd p - snd q) + abs (snd q - sy) \<le> 2 * (m - 1)"
      using cycle_span_bound__final_result[of 1 sy m "snd p" "snd q"] B P Q
      unfolding InRoom_def by auto
    show "RoundTripThroughTwo start p q \<le> RoundTripThroughTwo start (1,1) (n,m)"
      using X Y B assms(1,2) unfolding S RoundTripThroughTwo_def Manhattan_def
      by (simp add: abs_if; linarith)
  qed
  have L: "InRoom n m (1,1) \<and> InRoom n m (n,m)"
    using assms(1,2) by (simp add: InRoom_def)
  show ?thesis unfolding Spec_def MaxMin.max_value_of_subset_def
    apply (rule conjI)
    subgoal by (rule exI[of _ "((1,1),(n,m))"]; simp add: MaxMin.max_object_of_subset_def L U)
    using L by blast
qed

end
