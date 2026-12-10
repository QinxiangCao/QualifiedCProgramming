theory P020_1994B_fun_game_proof_lib imports P020_1994B_fun_game_goal begin

lemma binary_string_valid__game_results:
  fixes xs0 :: "int list"
  assumes h: "\<forall>k. 0 \<le> k \<and> k < Zlength xs0 \<longrightarrow> Znth k xs0 0 = 48 \<or> Znth k xs0 0 = 49"
  shows "Stdlib_StringLib.valid_string xs0"
  unfolding Stdlib_StringLib.valid_string_def Stdlib_StringLib.all_ascii_def Stdlib_StringLib.no_inner_nul_def
proof (rule conjI)
  show "\<forall>k. 0 \<le> k \<and> k < Zlength xs0 \<longrightarrow> 0 \<le> Znth k xs0 0 \<and> Znth k xs0 0 \<le> 127"
  proof (intro allI impI)
  fix k :: int
  assume hk: "0 \<le> k \<and> k < Zlength xs0"
    from h[rule_format, OF hk] show "0 \<le> Znth k xs0 0 \<and> Znth k xs0 0 \<le> 127" by auto
  qed
next
  show "\<forall>k. 0 \<le> k \<and> k < Zlength xs0 \<longrightarrow> Znth k xs0 0 \<noteq> 0"
  proof (intro allI impI)
  fix k :: int
  assume hk: "0 \<le> k \<and> k < Zlength xs0"
    from h[rule_format, OF hk] show "Znth k xs0 0 \<noteq> 0" by auto
  qed
qed

lemma strncmp_equal_length_zero_iff__game_results:
  fixes xs ys :: "int list" and n r :: int
  assumes NX: "n = Zlength xs" and NY: "n = Zlength ys"
    and V: "Stdlib_StringLib.valid_string xs"
    and C: "Stdlib_StringLib.strncmp_result xs ys n r"
  shows "r = 0 \<longleftrightarrow> xs = ys"
proof -
  obtain p where P: "0 \<le> p" "p \<le> n"
    and E: "\<forall>k. 0 \<le> k \<and> k < p \<longrightarrow>
      Znth k (Stdlib_StringLib.c_string xs) 0 = Znth k (Stdlib_StringLib.c_string ys) 0"
    and T: "(p=n \<and> r=0) \<or> (p<n \<and>
      r=Znth p (Stdlib_StringLib.c_string xs) 0-Znth p (Stdlib_StringLib.c_string ys) 0 \<and>
      (Znth p (Stdlib_StringLib.c_string xs) 0=0 \<or>
       Znth p (Stdlib_StringLib.c_string xs) 0 \<noteq> Znth p (Stdlib_StringLib.c_string ys) 0))"
    using C unfolding Stdlib_StringLib.strncmp_result_def by blast
  show ?thesis
  proof
    assume R: "r=0"
    have PN: "p=n"
    proof (rule ccontr)
      assume "p \<noteq> n"
      then have L: "p<n" and D: "Znth p (Stdlib_StringLib.c_string xs) 0=0"
        using T R by auto
      have I: "p < Stdlib_StringLib.string_length xs"
        using L NX unfolding Stdlib_StringLib.string_length_def by simp
      have Z: "Znth p xs 0=0"
        using D Stdlib_StringLib.c_string_Znth_inside[OF P(1) I, where d=0] by simp
      have N: "Znth p xs 0 \<noteq> 0"
        using V P(1) L NX unfolding Stdlib_StringLib.valid_string_def Stdlib_StringLib.no_inner_nul_def by auto
      show False using Z N by contradiction
    qed
    have K: "Znth k xs 0 = Znth k ys 0" if B: "0 \<le> k \<and> k < Zlength xs" for k
    proof -
      have X: "k < Stdlib_StringLib.string_length xs" and Y: "k < Stdlib_StringLib.string_length ys"
        using B NX NY unfolding Stdlib_StringLib.string_length_def by auto
      have EQ: "Znth k (Stdlib_StringLib.c_string xs) 0 = Znth k (Stdlib_StringLib.c_string ys) 0"
        using E[rule_format, of k] B NX PN by simp
      show ?thesis using EQ Stdlib_StringLib.c_string_Znth_inside[OF B[THEN conjunct1] X, where d=0]
        Stdlib_StringLib.c_string_Znth_inside[OF B[THEN conjunct1] Y, where d=0] by simp
    qed
    show "xs=ys" using NX NY K by (subst list_eq_ext[where d=0], auto)
  next
    assume "xs=ys"
    then show "r=0" using T by auto
  qed
qed
end
