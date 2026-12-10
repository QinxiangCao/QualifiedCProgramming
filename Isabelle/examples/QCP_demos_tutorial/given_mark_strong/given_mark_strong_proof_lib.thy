theory given_mark_strong_proof_lib imports given_mark_strong_goal begin

lemma shift_bounds__two_call_bounds:
  assumes "0 < (t::int)" "t < 10"
  shows "0 \<le> qcp_shiftl 1 (t + 2)" "qcp_shiftl 1 (t + 2) \<le> 2048"
proof -
  have n: "0 \<le> t + 2" "nat (t + 2) \<le> 11" using assms by auto
  have p: "(2::int) ^ nat (t + 2) \<le> 2 ^ (11::nat)"
    by (rule power_increasing[OF n(2)]) simp
  show "0 \<le> qcp_shiftl 1 (t + 2)"
    by (simp add: qcp_shiftl_nonnegative[OF n(1)])
  show "qcp_shiftl 1 (t + 2) \<le> 2048"
    using p by (simp add: qcp_shiftl_nonnegative[OF n(1)])
qed
end
