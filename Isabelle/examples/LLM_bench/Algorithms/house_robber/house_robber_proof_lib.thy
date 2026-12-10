theory house_robber_proof_lib imports house_robber_goal begin

lemma element_range__bounds:
  fixes l :: "int list" and n :: int
  assumes L: "Zlength l = n" and LO: "list_all ((\<le>) 0) l"
    and HI: "list_all ((\<ge>) 10000) l"
  shows "\<forall>k. 0 \<le> k \<and> k<n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 \<le> 10000"
proof (intro allI impI)
  fix k assume K: "0 \<le> k \<and> k<n"
  have I: "nat k < length l" using K L unfolding Zlength_def by linarith
  have M: "l ! nat k \<in> set l" by (rule nth_mem[OF I])
  show "0 \<le> Znth k l 0 \<and> Znth k l 0 \<le> 10000"
    using LO HI M I unfolding list_all_iff Positional.Znth_def by simp
qed

lemma take_range__bounds:
  fixes l :: "int list" and n i prev2 prev1 :: int
  assumes L: "Zlength l=n" and N: "n \<le> 100000"
    and LO: "list_all ((\<le>) 0) l" and HI: "list_all ((\<ge>) 10000) l"
    and I: "0 \<le> i" "i<n" and S: "HouseRobberDPState l i prev2 prev1"
  shows "0 \<le> prev2 + Znth i l 0 \<and> prev2 + Znth i l 0 \<le> 1000000000"
proof -
  have R: "\<forall>k. 0 \<le> k \<and> k<n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 \<le> 10000"
    by (rule element_range__bounds[OF L LO HI])
  have U: "prev2 + Znth i l 0 \<le> 1000000000"
    by (rule house_robber_take_value_bound[OF L N R I S])
  have P: "(i=0 \<and> prev2=0) \<or> (0<i \<and> RobPrefixOpt l (i-1) prev2)"
    using S unfolding HouseRobberDPState_def by blast
  have Z: "0 \<le> Znth i l 0" using R I by simp
  have V: "0 \<le> prev2"
  proof (cases "i=0")
    case True then show ?thesis using P by auto
  next
    case False
    have O: "RobPrefixOpt l (i-1) prev2" using P False by auto
    have B: "0 \<le> prev2 \<and> prev2 \<le> 10000*(i-1)"
      by (rule rob_prefix_opt_bound_by_len[OF _ R O]) (use I in linarith)
    show ?thesis using B by simp
  qed
  show ?thesis using Z V U by linarith
qed
end
