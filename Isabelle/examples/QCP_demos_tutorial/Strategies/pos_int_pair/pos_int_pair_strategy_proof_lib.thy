theory pos_int_pair_strategy_proof_lib imports pos_int_pair_strategy_goal begin

lemma true_and__field_rules: "(Interface.DerivedNamesSig.andp) (Interface.DerivedNamesSig.truep) P = P"
  unfolding Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.truep_def by auto

lemma pure_pair__field_rules:
  "(Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) c) ((Interface.DerivedNamesSig.coq_prop) d)) P = (Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) (c \<and> d)) P"
  unfolding Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def by auto

lemma emp_left__field_rules:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit"
  shows
  "(Interface.DerivedNamesSig.sepcon join) (Interface.DerivedNamesSig.emp is_unit) P = P"
proof (rule set_eqI)
  fix m
  show "m \<in> (Interface.DerivedNamesSig.sepcon join) (Interface.DerivedNamesSig.emp is_unit) P \<longleftrightarrow> m \<in> P"
  proof
    assume "m \<in> (Interface.DerivedNamesSig.sepcon join) (Interface.DerivedNamesSig.emp is_unit) P"
    then obtain u n where u: "is_unit u" and n: "n \<in> P" and j: "join u n m"
      unfolding Interface.DerivedNamesSig.sepcon_def Interface.DerivedNamesSig.emp_def by blast
    have "n = m" by (rule PrimitiveRuleSig.unit_spec[OF PR, OF u PrimitiveRuleSig.join_comm[OF PR, OF j]])
    with n show "m \<in> P" by simp
  next
    assume p: "m \<in> P"
    obtain u where u: "is_unit u" and j: "join m u m" using PrimitiveRuleSig.unit_join[OF PR, of m] by blast
    show "m \<in> (Interface.DerivedNamesSig.sepcon join) (Interface.DerivedNamesSig.emp is_unit) P"
      unfolding Interface.DerivedNamesSig.sepcon_def Interface.DerivedNamesSig.emp_def using p u PrimitiveRuleSig.join_comm[OF PR, OF j] by blast
  qed
qed

lemma extract_value__field_rules:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit"
  shows
  "(Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) c) ((Interface.DerivedNamesSig.sepcon join) (F x) B) \<subseteq>
   (Interface.DerivedNamesSig.sepcon join) ((Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) c) B)
     ((Interface.DerivedNamesSig.allp) (\<lambda>v. (Interface.DerivedNamesSig.wand join) ((Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) (v = x)) (Interface.DerivedNamesSig.emp is_unit)) (F v)))"
proof (rule subsetI)
  fix h
  assume "h \<in> (Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) c) ((Interface.DerivedNamesSig.sepcon join) (F x) B)"
  then obtain a b where c: c and j: "join a b h" and a: "a \<in> F x" and b: "b \<in> B"
    unfolding Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def Interface.DerivedNamesSig.sepcon_def by blast
  have w: "a \<in> (Interface.DerivedNamesSig.allp) (\<lambda>v. (Interface.DerivedNamesSig.wand join) ((Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) (v = x)) (Interface.DerivedNamesSig.emp is_unit)) (F v))"
    unfolding Interface.DerivedNamesSig.allp_def Interface.DerivedNamesSig.wand_def Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def Interface.DerivedNamesSig.emp_def
    using a PrimitiveRuleSig.unit_spec[OF PR] by auto
  show "h \<in> (Interface.DerivedNamesSig.sepcon join) ((Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) c) B)
     ((Interface.DerivedNamesSig.allp) (\<lambda>v. (Interface.DerivedNamesSig.wand join) ((Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) (v = x)) (Interface.DerivedNamesSig.emp is_unit)) (F v)))"
    using w
    unfolding Interface.DerivedNamesSig.sepcon_def Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
    using PrimitiveRuleSig.join_comm[OF PR, OF j] c b w by blast
qed

lemma extract_undef__field_rules:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit"
    and weak: "A \<subseteq> U"
  shows "(Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) c) ((Interface.DerivedNamesSig.sepcon join) A B) \<subseteq>
   (Interface.DerivedNamesSig.sepcon join) ((Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) c) B) ((Interface.DerivedNamesSig.wand join) (Interface.DerivedNamesSig.emp is_unit) U)"
proof (rule subsetI)
  fix h
  assume "h \<in> (Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) c) ((Interface.DerivedNamesSig.sepcon join) A B)"
  then obtain a b where c: c and j: "join a b h" and a: "a \<in> A" and b: "b \<in> B"
    unfolding Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def Interface.DerivedNamesSig.sepcon_def by blast
  have au: "a \<in> U" by (rule subsetD[OF weak a])
  have w: "a \<in> (Interface.DerivedNamesSig.wand join) (Interface.DerivedNamesSig.emp is_unit) U"
    unfolding Interface.DerivedNamesSig.wand_def Interface.DerivedNamesSig.emp_def using au PrimitiveRuleSig.unit_spec[OF PR] by auto
  show "h \<in> (Interface.DerivedNamesSig.sepcon join) ((Interface.DerivedNamesSig.andp) ((Interface.DerivedNamesSig.coq_prop) c) B) ((Interface.DerivedNamesSig.wand join) (Interface.DerivedNamesSig.emp is_unit) U)"
    using w
    unfolding Interface.DerivedNamesSig.sepcon_def Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
    using PrimitiveRuleSig.join_comm[OF PR, OF j] c b w by blast
qed

lemma sep_swap__field_rules:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit"
  shows "(Interface.DerivedNamesSig.sepcon join) A B = (Interface.DerivedNamesSig.sepcon join) B A"
  unfolding Interface.DerivedNamesSig.sepcon_def using PrimitiveRuleSig.join_comm[OF PR] by blast

lemma extract_value_right__field_rules:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit"
  shows "Interface.DerivedNamesSig.andp (Interface.DerivedNamesSig.coq_prop c)
      (Interface.DerivedNamesSig.sepcon join A (F x)) \<subseteq>
    Interface.DerivedNamesSig.sepcon join
      (Interface.DerivedNamesSig.andp (Interface.DerivedNamesSig.coq_prop c) A)
      (Interface.DerivedNamesSig.allp (\<lambda>v. Interface.DerivedNamesSig.wand join
        (Interface.DerivedNamesSig.andp (Interface.DerivedNamesSig.coq_prop (v = x))
          (Interface.DerivedNamesSig.emp is_unit)) (F v)))"
  by (subst (1) sep_swap__field_rules[OF PR]; rule extract_value__field_rules[OF PR])

lemma extract_undef_right__field_rules:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit" and weak: "B \<subseteq> U"
  shows "Interface.DerivedNamesSig.andp (Interface.DerivedNamesSig.coq_prop c)
      (Interface.DerivedNamesSig.sepcon join A B) \<subseteq>
    Interface.DerivedNamesSig.sepcon join
      (Interface.DerivedNamesSig.andp (Interface.DerivedNamesSig.coq_prop c) A)
      (Interface.DerivedNamesSig.wand join (Interface.DerivedNamesSig.emp is_unit) U)"
  by (subst (1) sep_swap__field_rules[OF PR]; rule extract_undef__field_rules[OF PR weak])

lemma pure_and__field_rules:
  "DerivedNamesSig.andp (DerivedNamesSig.coq_prop p) (DerivedNamesSig.coq_prop q) =
    DerivedNamesSig.coq_prop (p \<and> q)"
  unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by auto

lemma append_identity_wand__field_rules:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit"
    and H: "A \<subseteq> B"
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

lemma sep_guard_right__field_rules:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and A B :: "'m set" and p :: bool
  shows "DerivedNamesSig.sepcon join A (DerivedNamesSig.andp (DerivedNamesSig.coq_prop p) B) =
    DerivedNamesSig.andp (DerivedNamesSig.coq_prop p) (DerivedNamesSig.sepcon join A B)"
  unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by auto

lemma emp_right__field_rules:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u
  assumes PR: "PrimitiveRuleSig j u"
  shows "Interface.DerivedNamesSig.sepcon j A (Interface.DerivedNamesSig.emp u) = A"
proof -
  interpret P: PrimitiveRuleSig j u by fact
  show ?thesis
    unfolding Interface.DerivedNamesSig.sepcon_def Interface.DerivedNamesSig.emp_def
    by (auto dest: P.unit_spec) (metis P.unit_join)
qed

lemma wand_emp__field_rules:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u
  assumes PR: "PrimitiveRuleSig j u"
  shows "Interface.DerivedNamesSig.wand j (Interface.DerivedNamesSig.emp u)
    (Interface.DerivedNamesSig.emp u) = Interface.DerivedNamesSig.emp u"
proof -
  interpret P: PrimitiveRuleSig j u by fact
  show ?thesis unfolding Interface.DerivedNamesSig.wand_def Interface.DerivedNamesSig.emp_def
    by (auto dest: P.unit_spec) (metis P.unit_join)
qed

lemma sep_guard_set__field_rules:
  "Interface.DerivedNamesSig.sepcon j A {m. P \<and> m \<in> B} =
    {m. P \<and> m \<in> Interface.DerivedNamesSig.sepcon j A B}"
  unfolding Interface.DerivedNamesSig.sepcon_def by blast

lemma sep_empty__field_rules:
  "Interface.DerivedNamesSig.sepcon j A {} = {}"
  "Interface.DerivedNamesSig.sepcon j {} A = {}"
  unfolding Interface.DerivedNamesSig.sepcon_def by auto

lemma true_left__bounds:
  "DerivedNamesSig.andp DerivedNamesSig.truep P = P"
  unfolding DerivedNamesSig.andp_def DerivedNamesSig.truep_def by auto

lemma sep_unit__bounds:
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
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by auto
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

lemma append_identity_wand__bounds:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit"
    and H: "A \<subseteq> B"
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

lemma pure_frame__bounds:
  fixes J :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and U :: "'m \<Rightarrow> bool" and P :: "'m set"
  assumes PR: "PrimitiveRuleSig J U" and pure: "\<And>m. m \<in> P \<Longrightarrow> R"
  shows "DerivedNamesSig.derivable1
    (DerivedNamesSig.andp DerivedNamesSig.truep
      (DerivedNamesSig.sepcon J (DerivedNamesSig.emp U) P))
    (DerivedNamesSig.sepcon J
      (DerivedNamesSig.andp (DerivedNamesSig.andp DerivedNamesSig.truep (DerivedNamesSig.coq_prop R))
        (DerivedNamesSig.sepcon J (DerivedNamesSig.emp U) P))
      (DerivedNamesSig.wand J
        (DerivedNamesSig.andp DerivedNamesSig.truep (DerivedNamesSig.emp U))
        (DerivedNamesSig.andp DerivedNamesSig.truep (DerivedNamesSig.emp U))))"
proof -
  interpret PR: PrimitiveRuleSig J U by fact
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def DerivedNamesSig.wand_def
  proof (intro allI impI)
    fix m
    assume h: "m \<in> {m. m \<in> UNIV \<and> m \<in> {m. \<exists>a b. J a b m \<and> a \<in> {m. U m} \<and> b \<in> P}}"
    then obtain a b where j: "J a b m" and ua: "U a" and bp: "b \<in> P" by auto
    have bm: "b = m" by (rule PR.unit_spec[OF ua PR.join_comm[OF j]])
    have r: R using pure[OF bp] .
    obtain u where uu: "U u" and mu: "J m u m" using PR.unit_join[of m] by blast
    have wu: "\<forall>x y. J u x y \<longrightarrow> U x \<longrightarrow> U y"
    proof (intro allI impI)
      fix x y
      assume j: "J u x y" and ux: "U x"
      have xy: "x = y" by (rule PR.unit_spec[OF uu PR.join_comm[OF j]])
      show "U y" using ux xy by simp
    qed
    show "m \<in> {m. \<exists>a b. J a b m \<and>
      a \<in> {m. m \<in> {m. m \<in> UNIV \<and> m \<in> {m. R}} \<and>
        m \<in> {m. \<exists>a b. J a b m \<and> a \<in> {m. U m} \<and> b \<in> P}} \<and>
      b \<in> {m. \<forall>x y. J m x y \<longrightarrow>
        x \<in> {m. m \<in> UNIV \<and> m \<in> {m. U m}} \<longrightarrow>
        y \<in> {m. m \<in> UNIV \<and> m \<in> {m. U m}}}}"
      using h r mu wu by auto
  qed
qed
end
