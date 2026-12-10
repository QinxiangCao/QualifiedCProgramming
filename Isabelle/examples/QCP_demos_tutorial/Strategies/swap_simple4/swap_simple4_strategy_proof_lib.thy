theory swap_simple4_strategy_proof_lib imports swap_simple4_strategy_goal begin

lemma true_and__pair_unfold_fold:
  "DerivedNamesSig.andp DerivedNamesSig.truep P = P"
  unfolding DerivedNamesSig.andp_def DerivedNamesSig.truep_def by auto

lemma emp_left__pair_unfold_fold:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit"
  shows "DerivedNamesSig.sepcon join (DerivedNamesSig.emp is_unit) A = A"
proof (rule set_eqI)
  interpret P: PrimitiveRuleSig join is_unit by fact
  fix m
  show "m \<in> DerivedNamesSig.sepcon join (DerivedNamesSig.emp is_unit) A \<longleftrightarrow> m \<in> A"
  proof
    assume "m \<in> DerivedNamesSig.sepcon join (DerivedNamesSig.emp is_unit) A"
    then obtain u a where U: "is_unit u" and A: "a \<in> A" and J: "join u a m"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
    have "a = m" by (rule P.unit_spec[OF U P.join_comm[OF J]])
    with A show "m \<in> A" by simp
  next
    assume A: "m \<in> A"
    obtain u where U: "is_unit u" and J: "join m u m" using P.unit_join[of m] by blast
    show "m \<in> DerivedNamesSig.sepcon join (DerivedNamesSig.emp is_unit) A"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
      using A U P.join_comm[OF J] by blast
  qed
qed

lemma append_identity_wand__pair_unfold_fold:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit" and H: "A \<subseteq> B"
  shows "DerivedNamesSig.derivable1 A
    (DerivedNamesSig.sepcon join B
      (DerivedNamesSig.wand join (DerivedNamesSig.emp is_unit) (DerivedNamesSig.emp is_unit)))"
proof (unfold DerivedNamesSig.derivable1_def, intro allI impI)
  interpret P: PrimitiveRuleSig join is_unit by fact
  fix m assume M: "m \<in> A"
  obtain u where U: "is_unit u" and J: "join m u m" using P.unit_join[of m] by blast
  have W: "u \<in> DerivedNamesSig.wand join (DerivedNamesSig.emp is_unit) (DerivedNamesSig.emp is_unit)"
  proof (unfold DerivedNamesSig.wand_def DerivedNamesSig.emp_def, simp only: mem_Collect_eq, intro allI impI)
    fix a b assume K: "join u a b" and A: "is_unit a"
    have "a = b" by (rule P.unit_spec[OF U P.join_comm[OF K]])
    with A show "is_unit b" by simp
  qed
  show "m \<in> DerivedNamesSig.sepcon join B
    (DerivedNamesSig.wand join (DerivedNamesSig.emp is_unit) (DerivedNamesSig.emp is_unit))"
    unfolding DerivedNamesSig.sepcon_def using H M J W by blast
qed
end
