theory swap_simple2_strategy_proof_lib imports swap_simple2_strategy_goal begin

lemma pair_rules__pair_projection:
  "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
  by (unfold_locales; (use FunAssertion.SL.unit_join
    FunAssertion.SL.unit_spec FunAssertion.SL.join_comm
    FunAssertion.SL.join_assoc in blast))

lemma emp_left__pair_projection:
  assumes R: "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J (DerivedNamesSig.emp U) P = P"
proof -
  interpret R: PrimitiveRuleSig J U by fact
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix m
    assume "m \<in> R.sepcon R.emp P"
    then obtain u n where "U u" "J u n m" "n \<in> P"
      unfolding R.sepcon_def R.emp_def by blast
    then show "m \<in> P" using R.unit_spec R.join_comm by blast
  next
    fix m
    assume "m \<in> P"
    obtain u where "U u" "J m u m" using R.unit_join by blast
    then show "m \<in> R.sepcon R.emp P" using \<open>m \<in> P\<close> R.join_comm
      unfolding R.sepcon_def R.emp_def by blast
  qed
qed

lemma value_wand__pair_projection:
  assumes R: "PrimitiveRuleSig J U"
  shows "F x \<subseteq> DerivedNamesSig.allp (\<lambda>v. DerivedNamesSig.wand J
    (DerivedNamesSig.andp (DerivedNamesSig.coq_prop (v=x)) (DerivedNamesSig.emp U)) (F v))"
proof -
  interpret R: PrimitiveRuleSig J U by fact
  show ?thesis unfolding R.allp_def R.wand_def R.andp_def R.coq_prop_def R.emp_def
    by (auto dest: R.unit_spec)
qed

lemma frame_left__pair_projection:
  assumes R: "PrimitiveRuleSig J U" and PR: "P \<subseteq> target"
  shows "DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon J P Q) (DerivedNamesSig.sepcon J Q target)"
proof -
  interpret R: PrimitiveRuleSig J U by fact
  show ?thesis using PR R.join_comm unfolding R.derivable1_def R.sepcon_def by blast
qed

lemma frame_right__pair_projection:
  assumes "Q \<subseteq> target"
  shows "DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon J P Q) (DerivedNamesSig.sepcon J P target)"
  using assms unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast

lemma emp_wand__pair_projection:
  assumes R: "PrimitiveRuleSig J U" and FG: "F \<subseteq> target"
  shows "F \<subseteq> DerivedNamesSig.wand J (DerivedNamesSig.emp U) target"
proof -
  interpret R: PrimitiveRuleSig J U by fact
  show ?thesis using FG unfolding R.wand_def R.emp_def by (auto dest: R.unit_spec)
qed
end
