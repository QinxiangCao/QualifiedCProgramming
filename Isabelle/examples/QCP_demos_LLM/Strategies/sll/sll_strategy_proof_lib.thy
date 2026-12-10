theory sll_strategy_proof_lib imports sll_strategy_goal begin

lemma unit_elim__node_rules:
  "FunAssertion.SL.is_unit u \<Longrightarrow>
   FunAssertion.SL.join u a b \<Longrightarrow> a = b"
  using FunAssertion.SL.unit_spec FunAssertion.SL.join_comm by blast

lemma unit_wand__node_rules:
  "P \<subseteq> Q \<Longrightarrow> FunAssertion.SL.is_unit u \<Longrightarrow>
   u \<in> DerivedNamesSig.wand FunAssertion.SL.join P Q"
  unfolding DerivedNamesSig.wand_def
  using unit_elim__node_rules by blast

lemma identity_frame__node_rules:
  "P \<subseteq> DerivedNamesSig.sepcon FunAssertion.SL.join P
    (DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit))"
proof
  fix m assume M: "m \<in> P"
  obtain u where U: "FunAssertion.SL.is_unit u"
    "FunAssertion.SL.join m u m"
    using FunAssertion.SL.unit_join by blast
  have "u \<in> DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
    by (rule unit_wand__node_rules[OF subset_refl U(1)])
  then show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P
    (DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit))"
    unfolding DerivedNamesSig.sepcon_def using M U(2) by blast
qed

lemma unit_result__unit_frames:
  "FunAssertion.SL.is_unit u \<Longrightarrow>
   FunAssertion.SL.join u n m \<Longrightarrow> m = n"
  using FunAssertion.SL.unit_spec FunAssertion.SL.join_comm by blast

lemma unit_self__unit_frames:
  assumes "FunAssertion.SL.is_unit m"
  shows "FunAssertion.SL.join m m m"
proof -
  obtain u where U: "FunAssertion.SL.is_unit u"
    "FunAssertion.SL.join m u m"
    using FunAssertion.SL.unit_join by blast
  have "u = m" using unit_result__unit_frames[OF assms U(2)] by simp
  then show ?thesis using U(2) by simp
qed

lemma emp_left__unit_frames:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and P :: "'m set"
  assumes R: "PrimitiveRuleSig join is_unit"
  shows "Interface.DerivedNamesSig.sepcon join (Interface.DerivedNamesSig.emp is_unit) P = P"
proof -
  interpret R: PrimitiveRuleSig join is_unit by fact
  show ?thesis
proof (rule set_eqI)
  fix m
  show "m \<in> R.sepcon R.emp P \<longleftrightarrow> m \<in> P"
  proof
    assume "m \<in> R.sepcon R.emp P"
    then obtain u n where u: "is_unit u" and n: "n \<in> P"
      and j: "join u n m" unfolding R.sepcon_def R.emp_def by blast
    have "n = m" by (rule R.unit_spec[OF u R.join_comm[OF j]])
    with n show "m \<in> P" by simp
  next
    assume p: "m \<in> P"
    obtain u where u: "is_unit u" and j: "join m u m"
      using R.unit_join[of m] by blast
    show "m \<in> R.sepcon R.emp P"
      unfolding R.sepcon_def R.emp_def using u j p R.join_comm[OF j] by blast
  qed
qed
qed

lemma unit_left_eq__unit_frames:
  "FunAssertion.SL.is_unit u \<Longrightarrow>
    FunAssertion.SL.join u m n \<Longrightarrow> m = n"
  using FunAssertion.SL.unit_spec FunAssertion.SL.join_comm by blast
end
