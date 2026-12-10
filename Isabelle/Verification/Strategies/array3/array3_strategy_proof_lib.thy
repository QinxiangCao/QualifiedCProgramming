theory array3_strategy_proof_lib imports array3_strategy_goal begin

lemma emp_left__plane_rules:
  assumes R: "PrimitiveRuleSig j u"
  shows "DerivedNamesSig.sepcon j (DerivedNamesSig.emp u) P = P"
proof -
  interpret S: PrimitiveRuleSig j u by fact
  show ?thesis
  proof (rule set_eqI)
    fix h
    show "h \<in> S.sepcon S.emp P \<longleftrightarrow> h \<in> P"
    proof
      assume "h \<in> S.sepcon S.emp P"
      then obtain e p where "j e p h" "u e" "p \<in> P"
        unfolding S.sepcon_def S.emp_def by auto
      then show "h \<in> P" using S.unit_spec S.join_comm by blast
    next
      assume p: "h \<in> P"
      obtain e where "u e" "j h e h" using S.unit_join[of h] by blast
      with p show "h \<in> S.sepcon S.emp P"
        unfolding S.sepcon_def S.emp_def using S.join_comm by blast
    qed
  qed
qed

lemma split_wand__plane_rules:
  assumes R: "PrimitiveRuleSig j u"
    and H: "h \<in> DerivedNamesSig.sepcon j (N v) M"
  shows "h \<in> DerivedNamesSig.sepcon j M (DerivedNamesSig.allp (\<lambda>x.
    DerivedNamesSig.wand j (DerivedNamesSig.andp (DerivedNamesSig.coq_prop (x = v))
      (DerivedNamesSig.emp u)) (N x)))"
proof -
  interpret P: PrimitiveRuleSig j u by fact
  obtain a b where J: "j a b h" and A: "a \<in> N v" and B: "b \<in> M"
    using H unfolding P.sepcon_def by auto
  have "a \<in> P.allp (\<lambda>x. P.wand (P.andp (P.coq_prop (x = v)) P.emp) (N x))"
    using A unfolding P.allp_def P.wand_def P.andp_def P.coq_prop_def P.emp_def
    by (auto dest: P.unit_spec)
  with B P.join_comm[OF J] show ?thesis unfolding P.sepcon_def by blast
qed

lemma split_identity__plane_rules:
  assumes R: "PrimitiveRuleSig j u"
    and S: "h \<in> DerivedNamesSig.sepcon j N M"
  shows "h \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j M N)
    (DerivedNamesSig.allp (\<lambda>x. DerivedNamesSig.wand j (F x) (F x)))"
proof -
  interpret P: PrimitiveRuleSig j u by fact
  obtain a b where J: "j a b h" and A: "a \<in> N" and B: "b \<in> M"
    using S unfolding P.sepcon_def by auto
  have H: "h \<in> P.sepcon M N" using P.join_comm[OF J] A B unfolding P.sepcon_def by blast
  obtain e where U: "u e" and JU: "j h e h" using P.unit_join[of h] by blast
  have "e \<in> P.allp (\<lambda>x. P.wand (F x) (F x))"
    using U unfolding P.allp_def P.wand_def by (auto; metis P.unit_spec P.join_comm)
  with H JU show ?thesis unfolding P.sepcon_def by blast
qed

lemma swap_resources__plane_rules:
  "DerivedNamesSig.sepcon FunAssertion.SL.join P Q =
    DerivedNamesSig.sepcon FunAssertion.SL.join Q P"
  unfolding DerivedNamesSig.sepcon_def
  by (blast intro: FunAssertion.SL.join_comm)

lemma frame_emp_wand__plane_rules:
  "P \<subseteq> DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)) P"
proof
  fix s assume S: "s \<in> P"
  obtain u where U: "FunAssertion.SL.is_unit u"
    and J: "FunAssertion.SL.join s u s"
    using FunAssertion.SL.unit_join[rule_format, of s] by blast
  have W: "u \<in> DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
    unfolding DerivedNamesSig.wand_def DerivedNamesSig.emp_def
    using U FunAssertion.SL.unit_spec by blast
  show "s \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)) P"
    unfolding DerivedNamesSig.sepcon_def
    using S W FunAssertion.SL.join_comm[OF J] by blast
qed
end
