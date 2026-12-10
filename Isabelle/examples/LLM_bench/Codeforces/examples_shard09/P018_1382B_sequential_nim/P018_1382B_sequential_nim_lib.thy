theory P018_1382B_sequential_nim_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "ListLib.Positional" "AUXLib.AUX_Arithmetic"
begin

definition LeadingOnes :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "LeadingOnes piles k \<longleftrightarrow>
    (0 \<le> k \<and> k \<le> Zlength piles) \<and>
    (\<forall>i. 0 \<le> i \<and> i < k \<longrightarrow> Znth i piles 0 = 1) \<and>
    (k = Zlength piles \<or> Znth k piles 0 \<noteq> 1)"

definition FirstWins :: "int list \<Rightarrow> bool" where
  "FirstWins piles \<longleftrightarrow> (\<exists>k. LeadingOnes piles k \<and>
    ((k = Zlength piles \<and> even k = False) \<or>
     (k < Zlength piles \<and> even k = True)))"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre piles \<longleftrightarrow> True"

definition Spec :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec piles out \<longleftrightarrow>
    (out = 1 \<and> FirstWins piles) \<or> (out = 0 \<and> \<not> FirstWins piles)"

definition SolverReturnBridge :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "SolverReturnBridge out ret \<longleftrightarrow>
    (out = 1 \<and> ret = 1) \<or> (out = 0 \<and> ret = 0)"
  for out ret

lemma leading_ones_unique__return_semantics:
  "LeadingOnes piles k1 \<Longrightarrow> LeadingOnes piles k2 \<Longrightarrow> k1 = k2"
proof -
  assume h1: "LeadingOnes piles k1" and h2: "LeadingOnes piles k2"
  have n1: "0 \<le> k1" and n2: "0 \<le> k2"
    using h1 h2 unfolding LeadingOnes_def by auto
  have "\<not> k1 < k2"
  proof
    assume lt: "k1 < k2"
    have "Znth k1 piles 0 = 1"
      using h2 n1 lt unfolding LeadingOnes_def by blast
    then show False using h1 h2 lt unfolding LeadingOnes_def by auto
  qed
  moreover have "\<not> k2 < k1"
  proof
    assume lt: "k2 < k1"
    have "Znth k2 piles 0 = 1"
      using h1 n2 lt unfolding LeadingOnes_def by blast
    then show False using h1 h2 lt unfolding LeadingOnes_def by auto
  qed
  ultimately show ?thesis by linarith
qed

lemma even_of_nonnegative_rem_zero__return_semantics:
  fixes n :: int
  assumes "0 \<le> n" "zrem n 2 = 0"
  shows "even n = True"
proof -
  have "n mod 2 = 0" using rem_eq_mod[OF assms(1), of 2] assms(2) by simp
  then show ?thesis by presburger
qed

lemma odd_of_nonnegative_rem_nonzero__return_semantics:
  fixes n :: int
  assumes "0 \<le> n" "zrem n 2 \<noteq> 0"
  shows "even n = False"
proof -
  have "n mod 2 \<noteq> 0" using rem_eq_mod[OF assms(1), of 2] assms(2) by simp
  then show ?thesis by presburger
qed

lemma even_of_nonnegative_rem_not_one__return_semantics:
  fixes n :: int
  assumes "0 \<le> n" "zrem n 2 \<noteq> 1"
  shows "even n = True"
proof -
  have bounds: "0 \<le> zrem n 2 \<and> zrem n 2 < 2"
    by (rule rem_nonneg_bounds[OF assms(1)]) simp
  have "zrem n 2 = 0" using bounds assms(2) by linarith
  then show ?thesis by (rule even_of_nonnegative_rem_zero__return_semantics[OF assms(1)])
qed

end
