theory modular_power_proof_lib imports modular_power_goal begin

lemma residue_normalization__loop_transitions:
  fixes x m :: int
  assumes "0 \<le> x" "2 \<le> m" "m \<le> 100000"
  shows "zrem x m = x mod m"
    "signed_last_nbits (zrem x m) 32 = x mod m"
    "0 \<le> signed_last_nbits (zrem x m) 32"
    "signed_last_nbits (zrem x m) 32 < m"
proof -
  have M: "0 < m" using assms by linarith
  have R: "zrem x m = x mod m"
    unfolding zrem_as_difference zquot_pos_pos[OF assms(1) M]
    using div_mult_mod_eq[of x m] by linarith
  have C: "signed_last_nbits (zrem x m) 32 = zrem x m"
    by (rule modular_residue_int) (use assms in auto)
  show "zrem x m = x mod m" by fact
  show "signed_last_nbits (zrem x m) 32 = x mod m" using C R by simp
  show "0 \<le> signed_last_nbits (zrem x m) 32" using C R M by simp
  show "signed_last_nbits (zrem x m) 32 < m" using C R M by simp
qed

lemma quotient_normalization__loop_transitions:
  fixes b :: int
  assumes "0 \<le> b"
  shows "zquot b 2 = b div 2" "zrem b 2 = b mod 2" "0 \<le> zquot b 2"
proof -
  show Q: "zquot b 2 = b div 2" by (rule zquot_pos_pos[OF assms]) simp
  show "zrem b 2 = b mod 2"
    unfolding zrem_as_difference Q
    using div_mult_mod_eq[of b 2] by linarith
  show "0 \<le> zquot b 2" using Q assms by simp
qed
end
