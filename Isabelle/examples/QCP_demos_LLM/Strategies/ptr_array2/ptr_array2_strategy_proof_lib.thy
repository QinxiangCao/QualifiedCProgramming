theory ptr_array2_strategy_proof_lib imports ptr_array2_strategy_goal begin

lemma emp_left__char_rows:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u"
  shows "DerivedNamesSig.sepcon j (DerivedNamesSig.emp u) P = P"
proof -
  interpret R: PrimitiveRuleSig j u by fact
  show ?thesis
proof (rule set_eqI, rule iffI)
  fix m assume "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.emp u) P"
  then obtain e p where U: "u e" and J: "j e p m" and P: "p \<in> P"
    unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
  have "p=m" by (rule R.unit_spec[OF U R.join_comm[OF J]])
  with P show "m \<in> P" by simp
next
  fix m assume P: "m \<in> P"
  obtain e where U: "u e" and J: "j m e m" using R.unit_join[of m] by blast
  show "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.emp u) P"
    unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def using U R.join_comm[OF J] P by blast
qed
qed

lemma sep_swap__char_rows:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u"
  shows "DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j A B) C =
    DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j C B) A"
proof -
  interpret R: PrimitiveRuleSig j u by fact
  show ?thesis
proof (rule set_eqI, rule iffI)
  fix m assume "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j A B) C"
  then obtain a b c ab where J: "j a b ab" "j ab c m"
    and M: "a \<in> A" "b \<in> B" "c \<in> C" unfolding DerivedNamesSig.sepcon_def by blast
  obtain bc where K: "j b c bc" "j a bc m" using R.join_assoc[OF J(1) J(2)] by blast
  show "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j C B) A"
    unfolding DerivedNamesSig.sepcon_def using R.join_comm[OF K(1)] R.join_comm[OF K(2)] M by blast
next
  fix m assume "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j C B) A"
  then obtain c b a cb where J: "j c b cb" "j cb a m"
    and M: "a \<in> A" "b \<in> B" "c \<in> C" unfolding DerivedNamesSig.sepcon_def by blast
  obtain ba where K: "j b a ba" "j c ba m" using R.join_assoc[OF J(1) J(2)] by blast
  show "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j A B) C"
    unfolding DerivedNamesSig.sepcon_def using R.join_comm[OF K(1)] R.join_comm[OF K(2)] M by blast
qed
qed

lemma saved_value__char_rows:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u" and M: "m \<in> P t"
  shows "m \<in> DerivedNamesSig.allp (\<lambda>v. DerivedNamesSig.wand j
    {a. v=t \<and> u a} (P v))"
proof -
  interpret R: PrimitiveRuleSig j u by fact
  show ?thesis
    unfolding DerivedNamesSig.allp_def DerivedNamesSig.wand_def
    apply (simp only: mem_Collect_eq UNIV_I simp_thms)
  proof (intro allI impI)
    fix v a b
    assume J: "j m a b" and V: "v=t \<and> u a"
    have E: "m=b" by (rule R.unit_spec[OF V[THEN conjunct2] J])
    show "b \<in> P v" using M E V by simp
  qed
qed

lemma emp_wand__char_rows:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u"
  shows "DerivedNamesSig.emp u \<subseteq> DerivedNamesSig.wand j (DerivedNamesSig.emp u) (DerivedNamesSig.emp u)"
proof -
  interpret R: PrimitiveRuleSig j u by fact
  show ?thesis unfolding DerivedNamesSig.wand_def DerivedNamesSig.emp_def using R.unit_spec by blast
qed

lemma read_ramify__char_rows:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u"
    and M: "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j (P t) Q) S"
  shows "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j S Q)
    (DerivedNamesSig.allp (\<lambda>v. DerivedNamesSig.wand j
      {a. v=t \<and> u a} (P v)))"
proof -
  have "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j S Q) (P t)"
    using M sep_swap__char_rows[OF PR, of "P t" Q S] by simp
  then obtain a b where J: "j a b m" and A: "a \<in> DerivedNamesSig.sepcon j S Q" and B: "b \<in> P t"
    unfolding DerivedNamesSig.sepcon_def by blast
  have W: "b \<in> DerivedNamesSig.allp (\<lambda>v. DerivedNamesSig.wand j
      {a. v=t \<and> u a} (P v))"
    by (rule saved_value__char_rows[where P=P and t=t and m=b, OF PR B])
  show ?thesis using J A W unfolding DerivedNamesSig.sepcon_def by blast
qed

lemma frame_unit_wand__char_rows:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u" and M: "m \<in> P"
  shows "m \<in> DerivedNamesSig.sepcon j P (DerivedNamesSig.wand j (DerivedNamesSig.emp u) (DerivedNamesSig.emp u))"
proof -
  interpret R: PrimitiveRuleSig j u by fact
  obtain e where E: "u e" and J: "j m e m" using R.unit_join[of m] by blast
  have W: "e \<in> DerivedNamesSig.wand j (DerivedNamesSig.emp u) (DerivedNamesSig.emp u)"
    using emp_wand__char_rows[OF PR] E unfolding DerivedNamesSig.emp_def by blast
  show ?thesis using J M W unfolding DerivedNamesSig.sepcon_def by blast
qed
end
