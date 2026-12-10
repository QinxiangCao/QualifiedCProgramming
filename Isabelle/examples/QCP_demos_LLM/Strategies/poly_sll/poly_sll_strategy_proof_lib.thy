theory poly_sll_strategy_proof_lib imports poly_sll_strategy_goal begin

lemma truth_and__list_resources:
  "DerivedNamesSig.andp DerivedNamesSig.truep P = P"
  unfolding DerivedNamesSig.andp_def DerivedNamesSig.truep_def by auto

lemma pure_truth_and__list_resources:
  "DerivedNamesSig.andp (DerivedNamesSig.coq_prop True) P = P"
  unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by auto

lemma unit_wand__list_resources:
  "DerivedNamesSig.emp FunAssertion.SL.is_unit \<subseteq>
    DerivedNamesSig.wand FunAssertion.SL.join P P"
  unfolding DerivedNamesSig.emp_def DerivedNamesSig.wand_def
  using FunAssertion.SL.unit_spec FunAssertion.SL.join_comm
  by blast

lemma sep_comm__list_resources:
  "DerivedNamesSig.sepcon FunAssertion.SL.join P Q =
    DerivedNamesSig.sepcon FunAssertion.SL.join Q P"
  unfolding DerivedNamesSig.sepcon_def
  using FunAssertion.SL.join_comm by blast

lemma sep_interchange__list_resources:
  "DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.sepcon FunAssertion.SL.join P A)
    (DerivedNamesSig.sepcon FunAssertion.SL.join Q B) =
    DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.sepcon FunAssertion.SL.join P Q)
    (DerivedNamesSig.sepcon FunAssertion.SL.join A B)"
  by (simp only: poly_sll_lib.QCP32BE_Operations.sep_assoc;
    metis poly_sll_lib.QCP32BE_Operations.sep_assoc sep_comm__list_resources)

lemma frame_unit_wand__list_resources:
  "P \<subseteq> DerivedNamesSig.sepcon FunAssertion.SL.join P
    (DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit))"
  using poly_sll_lib.QCP32BE_Operations.sep_subset[OF unit_wand__list_resources, of P]
  by (simp only: poly_sll_lib.QCP32BE_Operations.sep_unit)

lemma entails_subset__list_resources: "DerivedNamesSig.derivable1 P Q = (P \<subseteq> Q)"
  unfolding DerivedNamesSig.derivable1_def by blast

lemma sep_swap__list_resources:
  "DerivedNamesSig.sepcon FunAssertion.SL.join (DerivedNamesSig.sepcon FunAssertion.SL.join P Q) R = DerivedNamesSig.sepcon FunAssertion.SL.join (DerivedNamesSig.sepcon FunAssertion.SL.join P R) Q"
  by (metis QCP32BE_Operations.sep_assoc sep_comm__list_resources)

lemma wand_unit__list_resources:
  "DerivedNamesSig.wand FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit)
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) =
    DerivedNamesSig.emp FunAssertion.SL.is_unit"
  unfolding DerivedNamesSig.emp_def DerivedNamesSig.wand_def
  using FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
    FunAssertion.SL.join_comm by blast

lemma append_unit__list_resources:
  "DerivedNamesSig.emp FunAssertion.SL.is_unit \<subseteq> Q \<Longrightarrow> P \<subseteq> DerivedNamesSig.sepcon FunAssertion.SL.join P Q"
  unfolding DerivedNamesSig.emp_def DerivedNamesSig.sepcon_def
  using FunAssertion.SL.unit_join by blast

lemma truth_and__units_equalities:
  "DerivedNamesSig.andp DerivedNamesSig.truep P = P"
  unfolding DerivedNamesSig.andp_def DerivedNamesSig.truep_def by auto

lemma emp_wand_subset__units_equalities:
  "P \<subseteq> Q \<Longrightarrow>
   DerivedNamesSig.emp FunAssertion.SL.is_unit \<subseteq>
   DerivedNamesSig.wand FunAssertion.SL.join P Q"
  unfolding DerivedNamesSig.emp_def DerivedNamesSig.wand_def
  using FunAssertion.SL.unit_spec FunAssertion.SL.join_comm by blast

lemma frame_wand_unit__units_equalities:
  "P \<subseteq> DerivedNamesSig.sepcon FunAssertion.SL.join P
    (DerivedNamesSig.wand FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      (DerivedNamesSig.emp FunAssertion.SL.is_unit))"
  unfolding DerivedNamesSig.sepcon_def
  using emp_wand_subset__units_equalities[OF subset_refl]
    FunAssertion.SL.unit_join
  unfolding DerivedNamesSig.emp_def by blast

lemma wand_unit__units_equalities:
  "DerivedNamesSig.wand FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit)
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) =
    DerivedNamesSig.emp FunAssertion.SL.is_unit"
  unfolding DerivedNamesSig.emp_def DerivedNamesSig.wand_def
  using FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
    FunAssertion.SL.join_comm by blast

lemma equality_resource__units_equalities:
  fixes P :: "'a \<Rightarrow> FunAssertion.SL.model set"
  shows "(\<exists>e p. FunAssertion.SL.join e p m \<and>
      FunAssertion.SL.is_unit e \<and> p \<in> P x) \<longrightarrow>
    (\<exists>e p. FunAssertion.SL.join e p m \<and>
      FunAssertion.SL.is_unit e \<and>
      (\<forall>y n z. FunAssertion.SL.join p n z \<longrightarrow>
        (x = y \<and> FunAssertion.SL.is_unit n) \<longrightarrow>
        (\<exists>a b. FunAssertion.SL.join a b z \<and>
          FunAssertion.SL.is_unit a \<and> b \<in> P y)))"
proof
  assume "\<exists>e p. FunAssertion.SL.join e p m \<and>
      FunAssertion.SL.is_unit e \<and> p \<in> P x"
  then obtain e p where ep: "FunAssertion.SL.join e p m"
    and ue: "FunAssertion.SL.is_unit e" and px: "p \<in> P x" by blast
  have pe: "FunAssertion.SL.join p e m"
    using ep by (rule FunAssertion.SL.join_comm)
  have pm: "p = m" using ue pe by (rule FunAssertion.SL.unit_spec)
  have mx: "m \<in> P x" using px pm by simp
  obtain u where uu: "FunAssertion.SL.is_unit u"
    and mu: "FunAssertion.SL.join m u m"
    using FunAssertion.SL.unit_join by blast
  have um: "FunAssertion.SL.join u m m"
    using mu by (rule FunAssertion.SL.join_comm)
  show "\<exists>e p. FunAssertion.SL.join e p m \<and>
      FunAssertion.SL.is_unit e \<and>
      (\<forall>y n z. FunAssertion.SL.join p n z \<longrightarrow>
        (x = y \<and> FunAssertion.SL.is_unit n) \<longrightarrow>
        (\<exists>a b. FunAssertion.SL.join a b z \<and>
          FunAssertion.SL.is_unit a \<and> b \<in> P y))"
  proof (rule exI[where x=u], rule exI[where x=m], intro conjI)
    show "FunAssertion.SL.join u m m" by (rule um)
    show "FunAssertion.SL.is_unit u" by (rule uu)
    show "\<forall>y n z. FunAssertion.SL.join m n z \<longrightarrow>
        (x = y \<and> FunAssertion.SL.is_unit n) \<longrightarrow>
        (\<exists>a b. FunAssertion.SL.join a b z \<and>
          FunAssertion.SL.is_unit a \<and> b \<in> P y)"
    proof (intro allI impI)
      fix y n z
      assume j: "FunAssertion.SL.join m n z"
        and eq: "x = y \<and> FunAssertion.SL.is_unit n"
      have mz: "m = z" using eq j FunAssertion.SL.unit_spec by blast
      show "\<exists>a b. FunAssertion.SL.join a b z \<and>
          FunAssertion.SL.is_unit a \<and> b \<in> P y"
        using um uu mx eq mz by blast
    qed
  qed
qed
end
