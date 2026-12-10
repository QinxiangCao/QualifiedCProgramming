theory modular_inverse_proof_lib imports modular_inverse_goal begin

lemma bezout_remainder__remainder_branches:
  fixes a m x y :: int
  assumes bezout: "a*x + m*y = 1"
  shows "ModularInverse a m (Coqlib.zrem x m)"
    and "ModularInverse a m (Coqlib.zrem x m + m)"
proof -
  have first: "a * Coqlib.zrem x m + m * (y + a * Coqlib.zquot x m) = a*x + m*y"
    by (simp add: Coqlib.zrem_as_difference algebra_simps)
  show "ModularInverse a m (Coqlib.zrem x m)"
    unfolding ModularInverse_def
    using first bezout by (intro exI[where x="y + a * Coqlib.zquot x m"]) simp
  have second: "a * (Coqlib.zrem x m + m) + m * (y + a * Coqlib.zquot x m - a) = a*x + m*y"
    by (simp add: Coqlib.zrem_as_difference algebra_simps)
  show "ModularInverse a m (Coqlib.zrem x m + m)"
    unfolding ModularInverse_def
    using second bezout by (intro exI[where x="y + a * Coqlib.zquot x m - a"]) simp
qed

lemma remainder_bounds__remainder_branches:
  fixes x m :: int
  assumes "0 < m"
  shows "0 \<le> Coqlib.zrem x m + m" "Coqlib.zrem x m < m"
proof -
  have "-m + 1 \<le> Coqlib.zrem x m \<and> Coqlib.zrem x m \<le> m - 1"
    using smod_int_range[of m x] assms
    unfolding Coqlib.zrem_def by simp
  then show "0 \<le> Coqlib.zrem x m + m" "Coqlib.zrem x m < m" by linarith+
qed
end
