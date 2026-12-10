theory P021_2030C_a_true_battle_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "ListLib.Positional"
begin

definition HasAdjacentOnes :: "int list \<Rightarrow> bool" where
  "HasAdjacentOnes xs \<longleftrightarrow> (\<exists>i. 0 \<le> i \<and> i + 1 < Zlength xs \<and>
    Znth i xs 0 = 49 \<and> Znth (i + 1) xs 0 = 49)"

definition NoAdjacentOnesBefore :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "NoAdjacentOnesBefore xs limit \<longleftrightarrow> (\<forall>i. 0 \<le> i \<and> i < limit \<longrightarrow>
    Znth i xs 0 \<noteq> 49 \<or> Znth (i + 1) xs 0 \<noteq> 49)"

definition WinningCriterion :: "int list \<Rightarrow> bool" where
  "WinningCriterion xs \<longleftrightarrow> Znth 0 xs 0 = 49 \<or>
    Znth (Zlength xs - 1) xs 0 = 49 \<or> HasAdjacentOnes xs"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre xs \<longleftrightarrow> (2 \<le> Zlength xs \<and> Zlength xs \<le> 200000) \<and>
    list_all (\<lambda>c. c = 48 \<or> c = 49) xs"

definition Spec :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec xs out \<longleftrightarrow> (out = 0 \<or> out = 1) \<and> (out = 1 \<longleftrightarrow> WinningCriterion xs)"

lemma no_adjacent_ones_before_succ__loop_transition:
  fixes xs :: "int list" and i :: int
  assumes "0 \<le> i"
    "NoAdjacentOnesBefore xs i"
    "Znth i xs 0 \<noteq> 49 \<or> Znth (i + 1) xs 0 \<noteq> 49"
  shows "NoAdjacentOnesBefore xs (i + 1)"
proof (unfold NoAdjacentOnesBefore_def, intro allI impI)
  fix k :: int
  assume K: "0 \<le> k \<and> k < i + 1"
  show "Znth k xs 0 \<noteq> 49 \<or> Znth (k + 1) xs 0 \<noteq> 49"
  proof (cases "k < i")
    case True
    then show ?thesis using assms(2) K unfolding NoAdjacentOnesBefore_def by blast
  next
    case False
    have "k = i" using K False by linarith
    then show ?thesis using assms(3) by simp
  qed
qed

lemma spec_zero_from_completed_scan__final_results:
  fixes xs :: "int list" and n i :: int
  assumes "n = Zlength xs" "0 \<le> i" "i \<le> n - 1" "i + 1 \<ge> n"
    "Znth 0 xs 0 \<noteq> 49" "Znth (Zlength xs - 1) xs 0 \<noteq> 49"
    "NoAdjacentOnesBefore xs i"
  shows "Spec xs 0"
proof -
  have I: "i = n - 1" using assms(3,4) by linarith
  have N: "\<not> HasAdjacentOnes xs"
  proof
    assume "HasAdjacentOnes xs"
    then obtain j where J: "0 \<le> j" "j + 1 < Zlength xs"
      "Znth j xs 0 = 49" "Znth (j + 1) xs 0 = 49"
      unfolding HasAdjacentOnes_def by blast
    have "j < i" using J(2) assms(1) I by linarith
    then show False using assms(7) J unfolding NoAdjacentOnesBefore_def by blast
  qed
  show ?thesis using assms(5,6) N unfolding Spec_def WinningCriterion_def by simp
qed

end
