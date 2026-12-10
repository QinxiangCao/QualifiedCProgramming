theory swap_simple3_strategy_proof_lib imports swap_simple3_strategy_goal begin

lemma true_left__pair_rules: "DerivedNamesSig.andp DerivedNamesSig.truep P = P"
  unfolding DerivedNamesSig.andp_def DerivedNamesSig.truep_def by auto

lemma sep_unit__pair_rules:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u
  assumes PR: "PrimitiveRuleSig j u"
  shows "DerivedNamesSig.sepcon j (DerivedNamesSig.emp u) A = A"
proof (rule set_eqI)
  interpret P: PrimitiveRuleSig j u by fact
  fix m
  show "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.emp u) A \<longleftrightarrow> m \<in> A"
  proof
    assume "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.emp u) A"
    then obtain v a where U: "u v" and A: "a \<in> A" and J: "j v a m"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
    have "a = m" by (rule P.unit_spec[OF U P.join_comm[OF J]])
    with A show "m \<in> A" by simp
  next
    assume A: "m \<in> A"
    obtain v where U: "u v" and J: "j m v m" using P.unit_join[of m] by blast
    show "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.emp u) A"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
      using A U P.join_comm[OF J] by blast
  qed
qed

lemma sep_swap__pair_rules:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u
  assumes PR: "PrimitiveRuleSig j u"
  shows "DerivedNamesSig.sepcon j A B = DerivedNamesSig.sepcon j B A"
  unfolding DerivedNamesSig.sepcon_def using PrimitiveRuleSig.join_comm[OF PR] by blast

lemma extract_value__pair_rules:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u
  assumes PR: "PrimitiveRuleSig j u"
  shows "DerivedNamesSig.sepcon j (F x) B \<subseteq>
    DerivedNamesSig.sepcon j B (DerivedNamesSig.allp (\<lambda>v.
      DerivedNamesSig.wand j
        (DerivedNamesSig.andp (DerivedNamesSig.coq_prop (v = x)) (DerivedNamesSig.emp u)) (F v)))"
proof (rule subsetI)
  interpret P: PrimitiveRuleSig j u by fact
  fix m
  assume "m \<in> DerivedNamesSig.sepcon j (F x) B"
  then obtain a b where A: "a \<in> F x" and B: "b \<in> B" and J: "j a b m"
    unfolding DerivedNamesSig.sepcon_def by blast
  have W: "a \<in> DerivedNamesSig.allp (\<lambda>v. DerivedNamesSig.wand j
      (DerivedNamesSig.andp (DerivedNamesSig.coq_prop (v = x)) (DerivedNamesSig.emp u)) (F v))"
    unfolding DerivedNamesSig.allp_def DerivedNamesSig.wand_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.emp_def
    using A P.unit_spec by auto
  show "m \<in> DerivedNamesSig.sepcon j B (DerivedNamesSig.allp (\<lambda>v.
      DerivedNamesSig.wand j
        (DerivedNamesSig.andp (DerivedNamesSig.coq_prop (v = x)) (DerivedNamesSig.emp u)) (F v)))"
    unfolding DerivedNamesSig.sepcon_def using B W P.join_comm[OF J] by blast
qed

lemma extract_undef__pair_rules:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u
  assumes PR: "PrimitiveRuleSig j u" and weak: "A \<subseteq> U"
  shows "DerivedNamesSig.sepcon j A B \<subseteq>
    DerivedNamesSig.sepcon j B (DerivedNamesSig.wand j (DerivedNamesSig.emp u) U)"
proof (rule subsetI)
  interpret P: PrimitiveRuleSig j u by fact
  fix m
  assume "m \<in> DerivedNamesSig.sepcon j A B"
  then obtain a b where A: "a \<in> A" and B: "b \<in> B" and J: "j a b m"
    unfolding DerivedNamesSig.sepcon_def by blast
  have AU: "a \<in> U" by (rule subsetD[OF weak A])
  have W: "a \<in> DerivedNamesSig.wand j (DerivedNamesSig.emp u) U"
    unfolding DerivedNamesSig.wand_def DerivedNamesSig.emp_def
    using AU P.unit_spec by auto
  show "m \<in> DerivedNamesSig.sepcon j B (DerivedNamesSig.wand j (DerivedNamesSig.emp u) U)"
    unfolding DerivedNamesSig.sepcon_def using B W P.join_comm[OF J] by blast
qed

lemma append_identity_wand__pair_rules:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u
  assumes PR: "PrimitiveRuleSig j u"
  shows "DerivedNamesSig.derivable1 A
    (DerivedNamesSig.sepcon j A (DerivedNamesSig.wand j (DerivedNamesSig.emp u) (DerivedNamesSig.emp u)))"
proof (unfold DerivedNamesSig.derivable1_def, intro allI impI)
  interpret P: PrimitiveRuleSig j u by fact
  fix m assume A: "m \<in> A"
  obtain v where U: "u v" and J: "j m v m" using P.unit_join[of m] by blast
  have W: "v \<in> DerivedNamesSig.wand j (DerivedNamesSig.emp u) (DerivedNamesSig.emp u)"
  proof (unfold DerivedNamesSig.wand_def DerivedNamesSig.emp_def, simp only: mem_Collect_eq, intro allI impI)
    fix a b assume K: "j v a b" and UA: "u a"
    have "a = b" by (rule P.unit_spec[OF U P.join_comm[OF K]])
    with UA show "u b" by simp
  qed
  show "m \<in> DerivedNamesSig.sepcon j A
      (DerivedNamesSig.wand j (DerivedNamesSig.emp u) (DerivedNamesSig.emp u))"
    unfolding DerivedNamesSig.sepcon_def using A J W by blast
qed
end
