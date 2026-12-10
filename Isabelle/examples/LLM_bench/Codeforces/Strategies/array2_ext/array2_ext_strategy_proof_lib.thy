theory array2_ext_strategy_proof_lib imports array2_ext_strategy_goal begin

lemma left_unit__int_mixed_reads:
  "DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P = P"
proof (rule set_eqI, rule iffI)
  fix h
  assume "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P"
  then obtain u v where u: "FunAssertion.SL.is_unit u"
    and v: "v \<in> P" and j: "FunAssertion.SL.join u v h"
    unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
  have "v = h" by (rule FunAssertion.SL.unit_spec[OF u FunAssertion.SL.join_comm[OF j]])
  with v show "h \<in> P" by simp
next
  fix h assume h: "h \<in> P"
  obtain u where u: "FunAssertion.SL.is_unit u"
    and j: "FunAssertion.SL.join h u h"
    using FunAssertion.SL.unit_join by blast
  have "FunAssertion.SL.join u h h" by (rule FunAssertion.SL.join_comm[OF j])
  with h u show "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P"
    unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
qed

lemma mixed_read_cell__int_mixed_reads:
  assumes selected: "\<And>v. Znth j row None = Some v \<Longrightarrow> P \<subseteq> S v"
  shows "DerivedNamesSig.derivable1 P
    (DerivedNamesSig.allp (\<lambda>v::int.
      DerivedNamesSig.wand FunAssertion.SL.join
        (DerivedNamesSig.andp (DerivedNamesSig.andp
          (DerivedNamesSig.andp DerivedNamesSig.truep
            (DerivedNamesSig.coq_prop (v = Array2.mixed_val row j)))
          (DerivedNamesSig.coq_prop (Array2.mixed_def row j)))
          (DerivedNamesSig.emp FunAssertion.SL.is_unit))
        (DerivedNamesSig.andp DerivedNamesSig.truep
          (DerivedNamesSig.sepcon FunAssertion.SL.join
            (DerivedNamesSig.emp FunAssertion.SL.is_unit) (S v)))))"
  using selected
  unfolding left_unit__int_mixed_reads
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.allp_def
    DerivedNamesSig.wand_def DerivedNamesSig.truep_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.emp_def
    left_unit__int_mixed_reads dest: Array2.mixed_def_val FunAssertion.SL.unit_spec)

lemma mixed_write_cell__int_mixed_reads:
  assumes weak: "P \<subseteq> Q"
  shows "DerivedNamesSig.derivable1 P
    (DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) Q)"
  using weak
  unfolding left_unit__int_mixed_reads
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.wand_def
    DerivedNamesSig.truep_def DerivedNamesSig.andp_def DerivedNamesSig.emp_def
    left_unit__int_mixed_reads dest: FunAssertion.SL.unit_spec)

lemma emp_left__char_mixed_reads:
  "DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P = P"
proof (rule set_eqI)
  fix st
  obtain e where e: "FunAssertion.SL.is_unit e"
    "FunAssertion.SL.join st e st"
    using FunAssertion.SL.unit_join by blast
  show "st \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P \<longleftrightarrow> st \<in> P"
    unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
    using e FunAssertion.SL.unit_spec FunAssertion.SL.join_comm by blast
qed

lemma reorder__char_mixed_reads:
  assumes "FunAssertion.SL.join a b ab" "FunAssertion.SL.join ab c st"
    "a \<in> A" "b \<in> B" "c \<in> C"
  shows "st \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.sepcon FunAssertion.SL.join C B) A"
proof -
  obtain bc where bc: "FunAssertion.SL.join b c bc"
    "FunAssertion.SL.join a bc st"
    using FunAssertion.SL.join_assoc[OF assms(1,2)] by blast
  show ?thesis unfolding DerivedNamesSig.sepcon_def
    using assms(3-5) bc FunAssertion.SL.join_comm by blast
qed

lemma true_and__array_conversions:
  "DerivedNamesSig.andp DerivedNamesSig.truep P = P"
  unfolding DerivedNamesSig.andp_def DerivedNamesSig.truep_def by simp

lemma emp_left__array_conversions:
  "DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P = P"
proof (rule set_eqI)
  fix st
  obtain e where e: "FunAssertion.SL.is_unit e"
    "FunAssertion.SL.join st e st"
    using FunAssertion.SL.unit_join by blast
  show "st \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P \<longleftrightarrow> st \<in> P"
    unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
    using e FunAssertion.SL.unit_spec FunAssertion.SL.join_comm by blast
qed

lemma wand_emp__array_conversions:
  "DerivedNamesSig.wand FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P = P"
proof (rule set_eqI)
  fix st
  show "st \<in> DerivedNamesSig.wand FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P \<longleftrightarrow> st \<in> P"
    unfolding DerivedNamesSig.wand_def DerivedNamesSig.emp_def
    using FunAssertion.SL.unit_join FunAssertion.SL.unit_spec by blast
qed

lemma guarded_conversion__array_conversions:
  assumes convert: "\<And>x. DerivedNamesSig.derivable1 (P (f x)) (Q x)"
  shows "DerivedNamesSig.derivable1 (P a)
    (DerivedNamesSig.allp (\<lambda>x. DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.andp (DerivedNamesSig.coq_prop (a = f x))
        (DerivedNamesSig.emp FunAssertion.SL.is_unit)) (Q x)))"
  using convert FunAssertion.SL.unit_spec
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.allp_def
    DerivedNamesSig.wand_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    DerivedNamesSig.emp_def
  by blast

lemma unit_left__mixed_row_merges:
  "DerivedNamesSig.sepcon FunAssertion.SL.join
     (DerivedNamesSig.emp FunAssertion.SL.is_unit) P = P"
proof (rule set_eqI)
  fix m
  show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P \<longleftrightarrow> m \<in> P"
  proof
    assume "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P"
    then obtain u n where U: "FunAssertion.SL.is_unit u"
      and J: "FunAssertion.SL.join u n m" and N: "n \<in> P"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
    have "n = m" by (rule FunAssertion.SL.unit_spec[OF U FunAssertion.SL.join_comm[OF J]])
    with N show "m \<in> P" by simp
  next
    assume M: "m \<in> P"
    obtain u where U: "FunAssertion.SL.is_unit u" and J: "FunAssertion.SL.join m u m"
      using FunAssertion.SL.unit_join by blast
    have "FunAssertion.SL.join u m m" by (rule FunAssertion.SL.join_comm[OF J])
    with U M show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
  qed
qed

lemma unit_wand_tail__mixed_row_merges:
  "P \<subseteq> DerivedNamesSig.sepcon FunAssertion.SL.join P
    (DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit))"
proof
  fix m assume M: "m \<in> P"
  obtain u where U: "FunAssertion.SL.is_unit u" and J: "FunAssertion.SL.join m u m"
    using FunAssertion.SL.unit_join by blast
  have W: "u \<in> DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
    using U FunAssertion.SL.unit_spec FunAssertion.SL.join_comm
    unfolding DerivedNamesSig.wand_def DerivedNamesSig.emp_def by blast
  show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P
    (DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit))"
    using J M W unfolding DerivedNamesSig.sepcon_def by blast
qed

lemma merge_wrap__mixed_row_merges:
  assumes H: "DerivedNamesSig.derivable1
    (DerivedNamesSig.sepcon FunAssertion.SL.join P Q) R"
  shows "DerivedNamesSig.derivable1
    (DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.sepcon FunAssertion.SL.join
        (DerivedNamesSig.emp FunAssertion.SL.is_unit) Q) P)
    (DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.sepcon FunAssertion.SL.join
        (DerivedNamesSig.emp FunAssertion.SL.is_unit) R)
      (DerivedNamesSig.wand FunAssertion.SL.join
        (DerivedNamesSig.emp FunAssertion.SL.is_unit)
        (DerivedNamesSig.emp FunAssertion.SL.is_unit)))"
proof -
  have swap: "DerivedNamesSig.sepcon FunAssertion.SL.join Q P \<subseteq> R"
    using H FunAssertion.SL.join_comm
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast
  have tail: "DerivedNamesSig.sepcon FunAssertion.SL.join Q P \<subseteq>
    DerivedNamesSig.sepcon FunAssertion.SL.join R
      (DerivedNamesSig.wand FunAssertion.SL.join
        (DerivedNamesSig.emp FunAssertion.SL.is_unit)
        (DerivedNamesSig.emp FunAssertion.SL.is_unit))"
    by (rule subset_trans[OF swap unit_wand_tail__mixed_row_merges])
  show ?thesis
    unfolding unit_left__mixed_row_merges DerivedNamesSig.derivable1_def
    using tail by blast
qed

lemma emp_sep__undef_row_splits:
  fixes P :: "FunAssertion.SL.model set"
  shows "DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P = P"
proof (rule set_eqI)
  fix h
  show "(h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P) = (h \<in> P)"
  proof
    assume "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P"
    then obtain u p where u: "FunAssertion.SL.is_unit u"
      and p: "p \<in> P" and j: "FunAssertion.SL.join u p h"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
    have "p = h"
      by (rule FunAssertion.SL.unit_spec[OF u FunAssertion.SL.join_comm[OF j]])
    with p show "h \<in> P" by simp
  next
    assume p: "h \<in> P"
    obtain u where u: "FunAssertion.SL.is_unit u"
      and j: "FunAssertion.SL.join h u h"
      using FunAssertion.SL.unit_join by blast
    show "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P"
      using u p FunAssertion.SL.join_comm[OF j]
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
  qed
qed

lemma identity_frame__undef_row_splits:
  fixes P A :: "FunAssertion.SL.model set"
  shows "P \<subseteq> DerivedNamesSig.sepcon FunAssertion.SL.join P
    (DerivedNamesSig.wand FunAssertion.SL.join A A)"
proof
  fix h
  assume p: "h \<in> P"
  obtain u where u: "FunAssertion.SL.is_unit u"
    and j: "FunAssertion.SL.join h u h"
    using FunAssertion.SL.unit_join by blast
  have w: "u \<in> DerivedNamesSig.wand FunAssertion.SL.join A A"
    unfolding DerivedNamesSig.wand_def
  proof (safe)
    fix n m
    assume nm: "FunAssertion.SL.join u n m" and n: "n \<in> A"
    have "n = m"
      by (rule FunAssertion.SL.unit_spec[OF u FunAssertion.SL.join_comm[OF nm]])
    with n show "m \<in> A" by simp
  qed
  show "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P
    (DerivedNamesSig.wand FunAssertion.SL.join A A)"
    using j p w unfolding DerivedNamesSig.sepcon_def by blast
qed

lemma emp_left__char_row_merges:
  "DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P = P"
proof (rule set_eqI)
  fix st
  show "st \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P \<longleftrightarrow> st \<in> P"
  proof
    assume "st \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P"
    then obtain u v where uv: "FunAssertion.SL.join u v st"
      and u: "FunAssertion.SL.is_unit u" and v: "v \<in> P"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
    have "v = st" by (rule FunAssertion.SL.unit_spec[OF u FunAssertion.SL.join_comm[OF uv]])
    with v show "st \<in> P" by simp
  next
    assume st: "st \<in> P"
    obtain u where u: "FunAssertion.SL.is_unit u" and j: "FunAssertion.SL.join st u st"
      using FunAssertion.SL.unit_join[THEN spec, of st] by blast
    show "st \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P"
      using st u FunAssertion.SL.join_comm[OF j]
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
  qed
qed

lemma add_empty_wand__char_row_merges:
  "Q \<subseteq> DerivedNamesSig.sepcon FunAssertion.SL.join Q
    (DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit))"
proof
  fix st assume st: "st \<in> Q"
  obtain u where u: "FunAssertion.SL.is_unit u" and j: "FunAssertion.SL.join st u st"
    using FunAssertion.SL.unit_join[THEN spec, of st] by blast
  have w: "u \<in> DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
  proof (clarsimp simp: DerivedNamesSig.wand_def DerivedNamesSig.emp_def)
    fix a b assume ab: "FunAssertion.SL.join u a b" and a: "FunAssertion.SL.is_unit a"
    have "u = b" by (rule FunAssertion.SL.unit_spec[OF a ab])
    with u show "FunAssertion.SL.is_unit b" by simp
  qed
  show "st \<in> DerivedNamesSig.sepcon FunAssertion.SL.join Q
    (DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit))"
    using st w j unfolding DerivedNamesSig.sepcon_def by blast
qed
end
