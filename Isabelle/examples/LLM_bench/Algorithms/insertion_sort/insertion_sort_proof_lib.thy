theory insertion_sort_proof_lib imports insertion_sort_goal begin

lemma sep_exchange__insertion_sort:
  "DerivedNamesSig.sepcon FunAssertion.SL.join P Q =
    DerivedNamesSig.sepcon FunAssertion.SL.join Q P"
  unfolding DerivedNamesSig.sepcon_def
  by (auto intro: FunAssertion.SL.join_comm)

lemma exit_negative__insertion_sort:
  fixes j i n :: int and a b c d e tail :: "int list" and key :: int
  assumes "j < 0" "l = a @ key # tail" "n = Zlength l" "i = Zlength a"
    "1 \<le> i" "i < n" "mset a = mset b" "increasing b"
    "b = c @ d" "e = (c @ Znth (j+1) b key # d) @ tail"
    "0 \<le> j+1" "j+1 = Zlength c" "strict_lowerbound key d"
  shows "\<exists>w0 w1 w2. replace_Znth (j+1) key e = w0 @ w2 \<and>
    l = w1 @ w2 \<and> i+1 = Zlength w1 \<and> 1 \<le> i+1 \<and> i+1 \<le> n \<and>
    mset w1 = mset w0 \<and> increasing w0"
proof -
  have J: "j = -1" using assms(1,11,12) by linarith
  have C: "c = []" using assms(12) J by simp
  have S: "increasing (key # d)" using assms(8,9,13) C by (cases d) auto
  have P: "mset a = mset d" using assms(7,9) C by simp
  show ?thesis
    apply (rule exI[where x="key # d"])
    apply (rule exI[where x="a @ [key]"])
    apply (rule exI[where x=tail])
    using assms S P
    by (auto simp: J C replace_Znth_def replace_nth_def add_ac)
qed

lemma exit_nonnegative__insertion_sort:
  fixes j i n :: int and a b c d e tail :: "int list" and key :: int
  assumes "Znth j e 0 \<le> key" "0 \<le> j" "l = a @ key # tail"
    "n = Zlength l" "i = Zlength a" "1 \<le> i" "i < n"
    "mset a = mset b" "increasing b" "b = c @ d"
    "e = (c @ Znth (j+1) b key # d) @ tail"
    "j+1 = Zlength c" "strict_lowerbound key d"
  shows "\<exists>w0 w1 w2. replace_Znth (j+1) key e = w0 @ w2 \<and>
    l = w1 @ w2 \<and> i+1 = Zlength w1 \<and> 1 \<le> i+1 \<and> i+1 \<le> n \<and>
    mset w1 = mset w0 \<and> increasing w0"
proof -
  have NE: "c \<noteq> []" using assms(2,12) by auto
  obtain p z where C: "c = p @ [z]" using NE by (cases c rule: rev_cases) auto
  have J: "j = int (length p)" using assms(12) C by simp
  have Z: "Znth j e 0 = z" using assms(11)
    by (simp add: C J Znth_def nth_append append_assoc)
  have B: "z \<le> key" using assms(1) Z by simp
  have S: "increasing (p @ z # key # d)"
    using increasing_middle[of p z d key] assms(9,10,13) B by (simp add: C)
  have P: "mset a = mset (p @ z # d)" using assms(8,10) by (simp add: C)
  show ?thesis
    apply (rule exI[where x="p @ z # key # d"])
    apply (rule exI[where x="a @ [key]"])
    apply (rule exI[where x=tail])
    using assms S P
    by (auto simp: J C replace_Znth_def replace_nth_def list_update_append append_assoc add_ac nat_add_distrib)
qed

lemma exhausted_tail__insertion_sort:
  assumes "i \<ge> n" "n = Zlength (xs @ ys)" "i = Zlength xs"
  shows "ys = []"
proof -
  have "int (length ys) = 0"
    using assms unfolding Zlength_def by simp
  then show ?thesis by simp
qed
end
