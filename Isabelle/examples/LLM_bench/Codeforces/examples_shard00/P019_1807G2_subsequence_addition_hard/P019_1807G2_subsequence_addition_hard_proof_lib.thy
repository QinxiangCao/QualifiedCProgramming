theory P019_1807G2_subsequence_addition_hard_proof_lib imports P019_1807G2_subsequence_addition_hard_goal begin

lemma initial_prefix__prefix_state:
  fixes xs :: "int list"
  assumes L: "1 \<le> Zlength xs" and H: "Znth 0 xs 0 = 1"
  shows "PrefixAdditionState xs 1 1"
proof -
  have R: "0 \<le> (0::int)" "0 < Zlength xs" using L by linarith+
  have S: "sublist 0 1 xs = [Znth 0 xs 0]"
    using sublist_single[OF R, where d=0] by simp
  show ?thesis unfolding PrefixAdditionState_def
    using L H by (simp add: S ListLib.sum_def)
qed

lemma step_prefix__prefix_state:
  fixes xs :: "int list" and i total :: int
  assumes P: "PrefixAdditionState xs i total"
    and I: "i < Zlength xs" and G: "Znth i xs 0 \<le> total"
  shows "PrefixAdditionState xs (i+1) (total + Znth i xs 0)"
proof -
  from P have A: "1 \<le> i" and B: "total = ListLib.sum (sublist 0 i xs)"
    and C: "Znth 0 xs 0 = 1"
    and D: "\<forall>j. 1 \<le> j \<and> j < i \<longrightarrow> Znth j xs 0 \<le> ListLib.sum (sublist 0 j xs)"
    unfolding PrefixAdditionState_def by simp_all
  have R: "0 \<le> i \<and> i < Zlength xs" using A I by linarith
  have S: "total + Znth i xs 0 = ListLib.sum (sublist 0 (i+1) xs)"
    using sum_sublist_succ__prefix_state[OF R] B by simp
  have E: "\<forall>j. 1 \<le> j \<and> j < i+1 \<longrightarrow> Znth j xs 0 \<le> ListLib.sum (sublist 0 j xs)"
  proof (intro allI impI)
    fix j :: int
    assume J: "1 \<le> j \<and> j < i+1"
    show "Znth j xs 0 \<le> ListLib.sum (sublist 0 j xs)"
    proof (cases "j < i")
      case True
      have "1 \<le> j \<and> j < i" using J True by simp
      then show ?thesis by (rule mp[OF spec[OF D]])
    next
      case False
      have "j = i" using J False by linarith
      then show ?thesis using G B by simp
    qed
  qed
  have A': "1 \<le> i+1" using A by linarith
  have I': "i+1 \<le> Zlength xs" using I by linarith
  show ?thesis unfolding PrefixAdditionState_def
    using A' I' S C E by simp
qed
end
