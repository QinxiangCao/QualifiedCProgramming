theory linear_modular_inverse_proof_lib imports linear_modular_inverse_goal begin

lemma positive_remainder__recurrence:
  fixes a b :: int
  assumes "0 \<le> a" "0 < b"
  shows "zrem a b = a mod b"
  using zquot_pos_pos[OF assms]
  by (simp add: zrem_as_difference minus_div_mult_eq_mod)

lemma prefix_bounds__recurrence:
  fixes p i :: int and vs :: "int list"
  assumes prime: "linear_modular_inverse_lib.PrimeForLinearInverse p"
    and ib: "2 \<le> i \<and> i < p"
    and prefix: "linear_modular_inverse_lib.ModularInversePrefix p i vs"
  shows "Znth (zrem p i - 1) vs 0 < p \<and>
    0 < Znth (zrem p i - 1) vs 0 \<and>
    p - zquot p i < p \<and> 0 < p - zquot p i \<and>
    zrem p i < i \<and> 1 \<le> zrem p i"
proof -
  have pp: "0 \<le> p" and ip: "0 < i" using ib by linarith+
  have q: "zquot p i = p div i" by (rule zquot_pos_pos[OF pp ip])
  have r: "zrem p i = p mod i" by (rule positive_remainder__recurrence[OF pp ip])
  note F = linear_modular_inverse_lib.linear_inverse_division_facts__recurrence_core[OF prime ib]
  have ri: "1 \<le> p mod i \<and> p mod i < i" using F by blast
  have C: "linear_modular_inverse_lib.CanonicalModularInverse p (p mod i)
    (Znth (p mod i - 1) vs 0)"
    by (rule mp[OF spec[OF prefix[unfolded linear_modular_inverse_lib.ModularInversePrefix_def], of "p mod i"] ri])
  show ?thesis using F C unfolding linear_modular_inverse_lib.CanonicalModularInverse_def q r by blast
qed

lemma prefix_step__recurrence:
  fixes p i q r :: int and vs :: "int list"
  assumes prime: "linear_modular_inverse_lib.PrimeForLinearInverse p"
    and ib: "2 \<le> i \<and> i < p"
    and qb: "q = zquot p i" and rb: "r = zrem p i"
    and len: "Zlength vs = i - 1"
    and prefix: "linear_modular_inverse_lib.ModularInversePrefix p i vs"
  shows "linear_modular_inverse_lib.ModularInversePrefix p (i+1)
    (vs @ [zrem ((p-zquot p i) * Znth (zrem p i - 1) vs 0) p])"
proof -
  have pn: "0 \<le> p" and pp: "0 < p" and ip: "0 < i" using ib by linarith+
  have Q: "zquot p i = p div i" by (rule zquot_pos_pos[OF pn ip])
  have R: "zrem p i = p mod i" by (rule positive_remainder__recurrence[OF pn ip])
  note B = prefix_bounds__recurrence[OF prime ib prefix]
  have pos: "0 \<le> (p-zquot p i) * Znth (zrem p i - 1) vs 0"
    using B by (intro mult_nonneg_nonneg; linarith)
  have M: "zrem ((p-zquot p i) * Znth (zrem p i - 1) vs 0) p =
      ((p-zquot p i) * Znth (zrem p i - 1) vs 0) mod p"
    by (rule positive_remainder__recurrence[OF pos pp])
  note E = linear_modular_inverse_lib.linear_inverse_prefix_extend__recurrence_core[OF prime ib refl refl len prefix]
  show ?thesis using E by (simp only: Q R M[unfolded Q R])
qed
end
