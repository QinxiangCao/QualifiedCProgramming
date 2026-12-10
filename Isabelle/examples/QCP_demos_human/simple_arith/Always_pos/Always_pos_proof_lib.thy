theory Always_pos_proof_lib imports Always_pos_goal begin

lemma quotient_cut__arith:
  fixes n k :: int
  assumes "0 \<le> n"
  shows "zquot n 4 < k \<longleftrightarrow> n < 4*k"
proof -
  have q: "zquot n 4 = n div 4" by (rule zquot_pos_pos[OF assms]) simp
  have rem: "0 \<le> n mod 4" "n mod 4 < 4" by simp_all
  have decomp: "n div 4 * 4 + n mod 4 = n" by (rule div_mult_mod_eq)
  show ?thesis unfolding q using rem decomp by linarith
qed
end
