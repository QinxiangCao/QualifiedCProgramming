theory NumberTheory_Test
  imports AUXLib.AUX_NumberTheory
begin

lemma signed_remainders:
  "zrem (-7) 3 = -1 \<and> (-7::int) mod 3 = 2 \<and> zrem 7 (-3) = 1"
  by (simp add: zrem_def signed_modulo_int_def)

lemma lcm_signs_and_zero:
  "AUX_Z.lcm (-6) 4 = 12 \<and> AUX_Z.lcm 6 (-4) = 12 \<and>
   AUX_Z.lcm 0 0 = 0 \<and> AUX_Z.lcm 0 7 = 0"
  by (simp add: AUX_Z.lcm_def gcd_int_def gcd_non_0_nat)

lemma signed_gcd_certificate:
  "Znumtheory.Zis_gcd 6 4 (-2) \<and> \<not> Znumtheory.rel_prime 6 4"
proof -
  have g: "gcd (6::int) 4 = 2" by (simp add: gcd_int_def gcd_non_0_nat)
  have cert: "Znumtheory.Zis_gcd 6 4 (-2)"
  proof (rule Znumtheory.Zis_gcd_intro)
    show "(-2::int) dvd 6" "(-2::int) dvd 4" by simp_all
    fix x :: int assume "x dvd 6" "x dvd 4"
    then have "x dvd gcd 6 4" by (rule gcd_greatest)
    then show "x dvd -2" using g by simp
  qed
  show ?thesis using cert g by (simp add: Znumtheory.Zgcd_1_rel_prime[symmetric])
qed

lemma divide_witness_order:
  "(a::int) dvd b \<longleftrightarrow> (\<exists>q. b = q*a)"
  by (auto simp: dvd_def mult.commute)

lemma bezout_all_integers:
  "AUX_Z.Bezout a b (gcd a b)"
  unfolding AUX_Z.Bezout_def by (rule bezout_int)

lemma parity_negative:
  "AUX_Z.even (-4) \<and> AUX_Z.odd (-3) \<and> \<not> AUX_Z.even (-3) \<and> AUX_Z.even 0"
  by (simp add: AUX_Z.even_def AUX_Z.odd_def)

lemma primality_boundaries:
  "Znumtheory.prime 2 \<and> Znumtheory.prime 7 \<and>
   \<not> Znumtheory.prime 1 \<and> \<not> Znumtheory.prime (-7) \<and> \<not> Znumtheory.prime 9"
  by (auto simp: Znumtheory.prime_eq_native dest: prime_ge_0_int)



end
