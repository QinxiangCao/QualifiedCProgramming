theory array2_strategy_proof_lib imports array2_strategy_goal begin

lemma emp_sep__matrix_ramification:
  "DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P = P"
proof (rule set_eqI, rule iffI)
  fix h
  assume "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P"
  then obtain u v where u: "FunAssertion.SL.is_unit u"
    and v: "v \<in> P" and j: "FunAssertion.SL.join u v h"
    unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
  have "v = h"
    by (rule FunAssertion.SL.unit_spec[OF u FunAssertion.SL.join_comm[OF j]])
  with v show "h \<in> P" by simp
next
  fix h assume h: "h \<in> P"
  obtain u where u: "FunAssertion.SL.is_unit u" and j: "FunAssertion.SL.join h u h"
    using FunAssertion.SL.unit_join by blast
  have "FunAssertion.SL.join u h h" by (rule FunAssertion.SL.join_comm[OF j])
  with h u show "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P"
    unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
qed

lemma merge_frame__matrix_ramification:
  assumes merge: "DerivedNamesSig.sepcon FunAssertion.SL.join Q P \<subseteq> R"
  shows "DerivedNamesSig.sepcon FunAssertion.SL.join P Q \<subseteq>
    DerivedNamesSig.sepcon FunAssertion.SL.join R
      (DerivedNamesSig.wand FunAssertion.SL.join
        (DerivedNamesSig.emp FunAssertion.SL.is_unit)
        (DerivedNamesSig.emp FunAssertion.SL.is_unit))"
proof
  fix h assume "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P Q"
  then obtain a b where j: "FunAssertion.SL.join a b h" and a: "a \<in> P" and b: "b \<in> Q"
    unfolding DerivedNamesSig.sepcon_def by blast
  have "FunAssertion.SL.join b a h" by (rule FunAssertion.SL.join_comm[OF j])
  with a b have "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join Q P"
    unfolding DerivedNamesSig.sepcon_def by blast
  with merge have r: "h \<in> R" by blast
  obtain u where u: "FunAssertion.SL.is_unit u" and hu: "FunAssertion.SL.join h u h"
    using FunAssertion.SL.unit_join by blast
  have w: "u \<in> DerivedNamesSig.wand FunAssertion.SL.join
        (DerivedNamesSig.emp FunAssertion.SL.is_unit)
        (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
  proof (unfold DerivedNamesSig.wand_def DerivedNamesSig.emp_def, clarify)
    fix x y assume j: "FunAssertion.SL.join u x y" and x: "FunAssertion.SL.is_unit x"
    have "u = y" by (rule FunAssertion.SL.unit_spec[OF x j])
    with u show "FunAssertion.SL.is_unit y" by simp
  qed
  show "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join R
      (DerivedNamesSig.wand FunAssertion.SL.join
        (DerivedNamesSig.emp FunAssertion.SL.is_unit)
        (DerivedNamesSig.emp FunAssertion.SL.is_unit))"
    unfolding DerivedNamesSig.sepcon_def using hu r w by blast
qed
end
