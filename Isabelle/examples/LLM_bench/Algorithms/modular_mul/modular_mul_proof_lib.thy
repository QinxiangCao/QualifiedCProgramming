theory modular_mul_proof_lib imports modular_mul_goal begin

lemma half_bounds__modular_all:
  fixes b :: int
  assumes "0 \<le> b" "b \<le> 2147483647"
  shows "0 \<le> zquot b 2 \<and> zquot b 2 \<le> 2147483647"
proof -
  have Q: "zquot b 2 = b div 2"
    by (rule zquot_pos_pos[OF assms(1)]) simp
  have "b div 2 \<le> b"
    using int_div_le_self[of b 2] assms by (cases "b = 0") auto
  then show ?thesis using assms by (simp add: Q)
qed

lemma odd_progress__modular_all:
  fixes b m :: int
  assumes "0 < b" "zrem b 2 = 1" "0 < m"
    "ModularMulProgress a0 b0 m a b r f"
  shows "ModularMulProgress a0 b0 m (zrem (a+a) m) (zquot b 2) (zrem (r+a) m) f"
proof -
  have Q: "zquot b 2 = b div 2"
    using assms by (simp add: zquot_def signed_divide_int_def)
  have R: "b mod 2 = 1"
    using assms by (simp add: zrem_def signed_modulo_int_def)
  show ?thesis unfolding Q
    by (rule modular_mul_progress_odd_step__odd_transition[OF R _ assms(4)]) (use assms in linarith)
qed

lemma even_remainder__modular_all:
  fixes b :: int
  assumes "0 < b" "zrem b 2 \<noteq> 1"
  shows "zrem b 2 = 0"
proof -
  have R: "zrem b 2 = b mod 2"
    using assms by (simp add: zrem_def signed_modulo_int_def sgn_if)
  have "0 \<le> b mod 2" "b mod 2 < 2" by simp_all
  then show ?thesis using assms R by linarith
qed
end
