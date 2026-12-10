theory swap_simple5_strategy_proof_lib imports swap_simple5_strategy_goal begin

lemma sep_emp_left__field_extraction:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool" and P :: "'m set"
  assumes PR: "PrimitiveRuleSig join is_unit"
  shows "DerivedNamesSig.sepcon join (DerivedNamesSig.emp is_unit) P = P"
proof -
  interpret R: PrimitiveRuleSig join is_unit by fact
  show ?thesis
    unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
    by (auto intro: R.join_comm dest: R.unit_spec; metis R.unit_join R.join_comm)
qed

lemma extract_value__field_extraction:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool" and P :: "'a \<Rightarrow> 'm set"
    and Q :: "'m set"
  assumes PR: "PrimitiveRuleSig join is_unit"
  shows "DerivedNamesSig.sepcon join (P x) Q \<subseteq>
    DerivedNamesSig.sepcon join Q
      (DerivedNamesSig.allp (\<lambda>v. DerivedNamesSig.wand join
        (DerivedNamesSig.andp (DerivedNamesSig.coq_prop (v = x))
          (DerivedNamesSig.emp is_unit)) (P v)))"
proof -
  interpret R: PrimitiveRuleSig join is_unit by fact
  have w: "\<And>m. m \<in> P x \<Longrightarrow> m \<in> DerivedNamesSig.allp
      (\<lambda>v. DerivedNamesSig.wand join
        (DerivedNamesSig.andp (DerivedNamesSig.coq_prop (v = x))
          (DerivedNamesSig.emp is_unit)) (P v))"
    unfolding DerivedNamesSig.allp_def DerivedNamesSig.wand_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.emp_def
    by (auto dest: R.unit_spec)
  show ?thesis unfolding DerivedNamesSig.sepcon_def
    using w by (blast intro: R.join_comm)
qed

lemma extract_value_rev__field_extraction:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool" and P :: "'a \<Rightarrow> 'm set" and Q :: "'m set"
  assumes PR: "PrimitiveRuleSig join is_unit"
  shows "DerivedNamesSig.sepcon join Q (P x) \<subseteq>
    DerivedNamesSig.sepcon join Q (DerivedNamesSig.allp (\<lambda>v.
      DerivedNamesSig.wand join (DerivedNamesSig.andp (DerivedNamesSig.coq_prop (v = x))
        (DerivedNamesSig.emp is_unit)) (P v)))"
proof -
  interpret R: PrimitiveRuleSig join is_unit by fact
  have "DerivedNamesSig.sepcon join Q (P x) \<subseteq> DerivedNamesSig.sepcon join (P x) Q"
    unfolding DerivedNamesSig.sepcon_def by (blast intro: R.join_comm)
  then show ?thesis
    by (rule subset_trans[OF _ extract_value__field_extraction[OF PR, where P=P and Q=Q and x=x]])
qed

lemma extract_undef__field_extraction:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool" and P Q U :: "'m set"
  assumes PR: "PrimitiveRuleSig join is_unit" and weaken: "P \<subseteq> U"
  shows "DerivedNamesSig.sepcon join P Q \<subseteq>
    DerivedNamesSig.sepcon join Q
      (DerivedNamesSig.wand join (DerivedNamesSig.emp is_unit) U)"
proof -
  interpret R: PrimitiveRuleSig join is_unit by fact
  have w: "\<And>m. m \<in> P \<Longrightarrow> m \<in>
      DerivedNamesSig.wand join (DerivedNamesSig.emp is_unit) U"
    using weaken unfolding DerivedNamesSig.wand_def DerivedNamesSig.emp_def
    by (auto dest: R.unit_spec)
  show ?thesis unfolding DerivedNamesSig.sepcon_def
    using w by (blast intro: R.join_comm)
qed

lemma extract_undef_rev__field_extraction:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool" and P Q U :: "'m set"
  assumes PR: "PrimitiveRuleSig join is_unit" and weaken: "P \<subseteq> U"
  shows "DerivedNamesSig.sepcon join Q P \<subseteq>
    DerivedNamesSig.sepcon join Q (DerivedNamesSig.wand join (DerivedNamesSig.emp is_unit) U)"
proof -
  interpret R: PrimitiveRuleSig join is_unit by fact
  have "DerivedNamesSig.sepcon join Q P \<subseteq> DerivedNamesSig.sepcon join P Q"
    unfolding DerivedNamesSig.sepcon_def by (blast intro: R.join_comm)
  then show ?thesis
    by (rule subset_trans[OF _ extract_undef__field_extraction[OF PR weaken, where Q=Q]])
qed

lemma sep_comm__pair_reassembly:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit"
  shows "DerivedNamesSig.sepcon join P Q = DerivedNamesSig.sepcon join Q P"
proof -
  interpret PR: PrimitiveRuleSig join is_unit by fact
  show ?thesis unfolding DerivedNamesSig.sepcon_def
    by (auto intro: PR.join_comm)
qed

lemma sep_unit_right__pair_reassembly:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit"
  shows "DerivedNamesSig.sepcon join P (DerivedNamesSig.emp is_unit) = P"
proof -
  interpret PR: PrimitiveRuleSig join is_unit by fact
  show ?thesis
  proof (rule set_eqI)
    fix m
    show "m \<in> DerivedNamesSig.sepcon join P (DerivedNamesSig.emp is_unit) \<longleftrightarrow> m \<in> P"
    proof
      assume "m \<in> DerivedNamesSig.sepcon join P (DerivedNamesSig.emp is_unit)"
      then obtain p u where J: "join p u m" and P: "p \<in> P" and U: "is_unit u"
        unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
      have "p = m" by (rule PR.unit_spec[OF U J])
      with P show "m \<in> P" by simp
    next
      assume P: "m \<in> P"
      obtain u where U: "is_unit u" and J: "join m u m"
        using PR.unit_join[of m] by blast
      show "m \<in> DerivedNamesSig.sepcon join P (DerivedNamesSig.emp is_unit)"
        unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def using P U J by blast
    qed
  qed
qed

lemma sep_unit_left__pair_reassembly:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit"
  shows "DerivedNamesSig.sepcon join (DerivedNamesSig.emp is_unit) P = P"
  by (simp only: sep_comm__pair_reassembly[OF PR]
      sep_unit_right__pair_reassembly[OF PR])

lemma wand_unit__pair_reassembly:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig join is_unit"
  shows "DerivedNamesSig.wand join (DerivedNamesSig.emp is_unit)
    (DerivedNamesSig.emp is_unit) = DerivedNamesSig.emp is_unit"
proof -
  interpret PR: PrimitiveRuleSig join is_unit by fact
  show ?thesis
  proof (rule set_eqI)
    fix m
    show "m \<in> DerivedNamesSig.wand join (DerivedNamesSig.emp is_unit)
      (DerivedNamesSig.emp is_unit) \<longleftrightarrow> m \<in> DerivedNamesSig.emp is_unit"
    proof
      assume W: "m \<in> DerivedNamesSig.wand join (DerivedNamesSig.emp is_unit)
        (DerivedNamesSig.emp is_unit)"
      obtain u where U: "is_unit u" and J: "join m u m"
        using PR.unit_join[of m] by blast
      show "m \<in> DerivedNamesSig.emp is_unit"
        using W U J unfolding DerivedNamesSig.wand_def DerivedNamesSig.emp_def by blast
    next
      assume M: "m \<in> DerivedNamesSig.emp is_unit"
      show "m \<in> DerivedNamesSig.wand join (DerivedNamesSig.emp is_unit)
        (DerivedNamesSig.emp is_unit)"
      proof (unfold DerivedNamesSig.wand_def, clarify)
        fix u v
        assume J: "join m u v" and U: "u \<in> DerivedNamesSig.emp is_unit"
        have "u = v" using PR.unit_spec[OF _ PR.join_comm[OF J]] M
          unfolding DerivedNamesSig.emp_def by blast
        with U show "v \<in> DerivedNamesSig.emp is_unit" by simp
      qed
    qed
  qed
qed
end
