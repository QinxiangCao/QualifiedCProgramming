theory P055_276D_little_girl_and_maximum_xor_proof_lib imports P055_276D_little_girl_and_maximum_xor_goal begin

lemma shifted_mask__xor_scan:
  fixes b :: int
  assumes B: "0 \<le> b" "b < 63"
  shows "IntLib.unsigned_last_nbits
    (IntLib.unsigned_last_nbits (qcp_shiftl 1 (b+1)) 64 - 1) 64 =
    2 ^ nat (b+1) - 1"
proof -
  have N: "0 \<le> b+1" and U: "b+1 < 64" using B by linarith+
  have P: "0 < (2::int) ^ nat (b+1)" by simp
  have L: "(2::int) ^ nat (b+1) < 2^64"
    using power_strict_increasing[of "nat (b+1)" 64 "2::int"] N U
    by simp
  have S: "qcp_shiftl 1 (b+1) = (2::int)^nat (b+1)"
    using qcp_shiftl_nonnegative[OF N, of 1] by simp
  show ?thesis
    unfolding S IntLib.unsigned_last_nbits_def IntLib.pow2_def zpow_def
    using P L by simp
qed

lemma singleton_maximum__xor_scan:
  fixes l r :: int
  assumes E: "qcp_lxor l r = 0"
  shows "Spec l r 0"
proof -
  have LR: "l = r"
  proof (rule bit_eqI)
    fix n :: nat
    have "bit (qcp_lxor l r) n = bit (0::int) n" using E by simp
    then show "bit l n = bit r n" by (simp add: bit_xor_iff)
  qed
  have C: "\<And>a b::int. l \<le> a \<and> a \<le> b \<Longrightarrow> b \<le> r \<Longrightarrow> a = l \<and> b = l"
    using LR by (intro conjI; linarith)
  show ?thesis
    unfolding Spec_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
    apply (rule exI[where x="0::int"])
    apply (rule conjI)
     apply (rule conjI)
    subgoal using LR by (intro exI[where x=l] exI[where x=l]; simp)
    subgoal by (auto; metis C xor_self_eq order_refl)
    by simp
qed
end
