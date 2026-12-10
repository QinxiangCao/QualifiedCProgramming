theory TheoryOfSequentCalculus
  imports "../Base"
begin

text \<open>
  Rocq: Rocq/unifysl/GeneralLogic/ProofTheory/TheoryOfSequentCalculus.v
  Rocq SHA-256: 97B84453050008EE25CEC16084CD9E38CFB7DC929B405DAA7AAE6635CB3C0A11
  Lean: Lean/unifysl/Unifysl/GeneralLogic/ProofTheory/TheoryOfSequentCalculus.lean
  Lean SHA-256: DAD5B6A6D39644E5DD35D4B89634E77C10C5AF9AD2EE795B7027A2A5C01388EB

  The four Rocq generator fields beginning with two underscores use the
  corresponding *_primitive names below because Isabelle identifiers cannot
  begin with an underscore.  This lexical rename is recorded in the
  declaration map.
\<close>

context Derivable
begin
notation derivable (infix "|---" 40)


definition DerivableRefl ::
  "bool" where
  "DerivableRefl \<longleftrightarrow> (\<forall>x. ((insert x empty_context) |--- x))"

definition DeductionWeaken ::
  "bool" where
  "DeductionWeaken \<longleftrightarrow>
    (\<forall>\<Phi> \<Psi> x. \<Phi> \<subseteq> \<Psi> \<longrightarrow> (\<Phi> |--- x) \<longrightarrow> (\<Psi> |--- x))"

definition DerivableAssu ::
  "bool" where
  "DerivableAssu \<longleftrightarrow>
    (\<forall>\<Phi> x. x \<in> \<Phi> \<longrightarrow> (\<Phi> |--- x))"

definition DeductionSubst1 ::
  "bool" where
  "DeductionSubst1 \<longleftrightarrow>
    (\<forall>\<Phi> x y. (\<Phi> |--- x) \<longrightarrow> ((insert x \<Phi>) |--- y) \<longrightarrow>
      (\<Phi> |--- y))"

definition DeductionSubst ::
  "bool" where
  "DeductionSubst \<longleftrightarrow>
    (\<forall>\<Phi> \<Psi> y. (\<forall>x. x \<in> \<Psi> \<longrightarrow> (\<Phi> |--- x)) \<longrightarrow>
      ((\<Phi> \<union> \<Psi>) |--- y) \<longrightarrow> (\<Phi> |--- y))"

definition DerivableFiniteWitnessed ::
  "bool" where
  "DerivableFiniteWitnessed \<longleftrightarrow>
    (\<forall>\<Phi> y. (\<Phi> |--- y) \<longrightarrow>
      (\<exists>xs. list_all (\<lambda>x. x \<in> \<Phi>) xs \<and> ((set xs) |--- y)))"

definition ContextualDerivableFiniteWitnessed ::
  "bool" where
  "ContextualDerivableFiniteWitnessed \<longleftrightarrow>
    (\<forall>\<Phi> \<Psi> y. ((\<Phi> \<union> \<Psi>) |--- y) \<longrightarrow>
      (\<exists>xs. list_all (\<lambda>x. x \<in> \<Psi>) xs \<and>
        ((\<Phi> \<union> set xs) |--- y)))"

lemma DeductionWeaken_DerivableFiniteWitnessed_2_ContextualDerivableFiniteWitnessed:
  assumes W: "DeductionWeaken"
    and FW: "DerivableFiniteWitnessed"
  shows "ContextualDerivableFiniteWitnessed"
proof (unfold Derivable.ContextualDerivableFiniteWitnessed_def, intro allI impI)
  fix \<Phi> \<Psi> y
  assume d: "(\<Phi> \<union> \<Psi>) |--- y"
  from FW d obtain xs where xs:
    "list_all (\<lambda>x. x \<in> \<Phi> \<union> \<Psi>) xs" "(set xs) |--- y"
    unfolding Derivable.DerivableFiniteWitnessed_def by blast
  let ?ys = "filter (\<lambda>x. x \<in> \<Psi> \<and> x \<notin> \<Phi>) xs"
  have all_ys: "list_all (\<lambda>x. x \<in> \<Psi>) ?ys"
    using xs(1) by (induction xs) auto
  have subset: "set xs \<subseteq> \<Phi> \<union> set ?ys"
    using xs(1) by (induction xs) auto
  have "(\<Phi> \<union> set ?ys) |--- y"
    using W subset xs(2) unfolding Derivable.DeductionWeaken_def by blast
  with all_ys show "\<exists>xs. list_all (\<lambda>x. x \<in> \<Psi>) xs \<and>
      ((\<Phi> \<union> set xs) |--- y)" by blast
qed

lemma DeductionWeaken_ContextualDerivableFiniteWitnessed_2_DerivableFiniteWitnessed:
  assumes CFW: "ContextualDerivableFiniteWitnessed"
  shows "DerivableFiniteWitnessed"
proof (unfold Derivable.DerivableFiniteWitnessed_def, intro allI impI)
  fix \<Phi> y
  assume d: "\<Phi> |--- y"
  have "({} \<union> \<Phi>) |--- y" using d by simp
  from CFW this obtain xs where
    "list_all (\<lambda>x. x \<in> \<Phi>) xs" "({} \<union> set xs) |--- y"
    unfolding Derivable.ContextualDerivableFiniteWitnessed_def by blast
  then show "\<exists>xs. list_all (\<lambda>x. x \<in> \<Phi>) xs \<and> ((set xs) |--- y)"
    by auto
qed

lemma DeductionSubst_2_DeductionSubst1:
  assumes S: "DeductionSubst"
  shows "DeductionSubst1"
proof (unfold Derivable.DeductionSubst1_def, intro allI impI)
  fix \<Phi> x y
  assume dx: "\<Phi> |--- x" and dy: "(insert x \<Phi>) |--- y"
  have each: "\<forall>z. z \<in> {x} \<longrightarrow> (\<Phi> |--- z)" using dx by simp
  have union: "\<Phi> \<union> {x} = insert x \<Phi>" by auto
  have rule: "\<And>\<Phi> \<Psi> y. (\<forall>z. z \<in> \<Psi> \<longrightarrow> (\<Phi> |--- z)) \<Longrightarrow>
      ((\<Phi> \<union> \<Psi>) |--- y) \<Longrightarrow> (\<Phi> |--- y)"
    using S unfolding Derivable.DeductionSubst_def by simp
  have united: "(\<Phi> \<union> {x}) |--- y" using dy unfolding union .
  show "\<Phi> |--- y"
    by (rule rule[OF each united])
qed

lemma DeductionWeaken_ContextualDerivableFiniteWitnessed_DeductionSubst1_2_DeductionSubst:
  assumes W: "DeductionWeaken"
    and CFW: "ContextualDerivableFiniteWitnessed"
    and S1: "DeductionSubst1"
  shows "DeductionSubst"
proof (unfold Derivable.DeductionSubst_def, intro allI impI)
  fix \<Phi> \<Psi> y
  assume each: "\<forall>x. x \<in> \<Psi> \<longrightarrow> (\<Phi> |--- x)"
    and d: "(\<Phi> \<union> \<Psi>) |--- y"
  from CFW d obtain xs where xs:
    "list_all (\<lambda>x. x \<in> \<Psi>) xs" "(\<Phi> \<union> set xs) |--- y"
    unfolding Derivable.ContextualDerivableFiniteWitnessed_def by blast
  have dxs: "list_all (derivable \<Phi>) xs"
    using xs(1) each by (induction xs) auto
  have eliminate:
    "\<And>xs y. list_all (derivable \<Phi>) xs \<Longrightarrow>
      ((\<Phi> \<union> set xs) |--- y) \<Longrightarrow> (\<Phi> |--- y)"
  proof -
    fix zs z
    assume dzs: "list_all (derivable \<Phi>) zs"
      and goal: "(\<Phi> \<union> set zs) |--- z"
    from dzs goal show "\<Phi> |--- z"
    proof (induction zs arbitrary: z)
      case Nil
      then show ?case by simp
    next
      case (Cons a zs)
      have da: "\<Phi> |--- a" and rest: "list_all (derivable \<Phi>) zs"
        using Cons.prems(1) by auto
      have da_big: "(\<Phi> \<union> set zs) |--- a"
        using W da unfolding Derivable.DeductionWeaken_def by blast
      have inserted: "(insert a (\<Phi> \<union> set zs)) |--- z"
        using Cons.prems(2) by (simp add: Un_ac)
      have reduced: "(\<Phi> \<union> set zs) |--- z"
        using S1 da_big inserted unfolding Derivable.DeductionSubst1_def by blast
      show ?case by (rule Cons.IH[OF rest reduced])
    qed
  qed
  show "\<Phi> |--- y" by (rule eliminate[OF dxs xs(2)])
qed

lemma DerivableRefl_DeductionWeaken_2_DerivableAssu:
  assumes R: "DerivableRefl"
    and W: "DeductionWeaken"
  shows "DerivableAssu"
  using R W unfolding Derivable.DerivableRefl_def empty_context_def Derivable.DeductionWeaken_def Derivable.DerivableAssu_def
  by blast

lemma DerivableAssu_2_DerivableRefl:
  "DerivableAssu \<Longrightarrow> DerivableRefl"
  unfolding Derivable.DerivableAssu_def Derivable.DerivableRefl_def empty_context_def by blast

end

locale BasicSequentCalculus_weak = Derivable derivable
  for derivable :: "'e logic_context \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes deduction_weaken_primitive:
      "\<And>\<Phi> \<Psi> x. \<Phi> \<subseteq> \<Psi> \<Longrightarrow> (\<Phi> |--- x) \<Longrightarrow> (\<Psi> |--- x)"
    and derivable_assum_primitive:
      "\<And>\<Phi> x. x \<in> \<Phi> \<Longrightarrow> (\<Phi> |--- x)"

locale BasicSequentCalculus_subst1 = Derivable derivable
  for derivable :: "'e logic_context \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes deduction_subst1_primitive:
    "\<And>\<Phi> x y. (\<Phi> |--- x) \<Longrightarrow> ((insert x \<Phi>) |--- y) \<Longrightarrow>
      (\<Phi> |--- y)"

locale BasicSequentCalculus_subst = Derivable derivable
  for derivable :: "'e logic_context \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes deduction_subst_primitive:
    "\<And>\<Phi> \<Psi> y. (\<And>x. x \<in> \<Psi> \<Longrightarrow> (\<Phi> |--- x)) \<Longrightarrow>
      ((\<Phi> \<union> \<Psi>) |--- y) \<Longrightarrow> (\<Phi> |--- y)"

locale BasicSequentCalculus_fw = Derivable derivable
  for derivable :: "'e logic_context \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable_finite_witnessed_primitive:
    "\<And>\<Phi> y. (\<Phi> |--- y) \<Longrightarrow>
      \<exists>xs. list_all (\<lambda>x. x \<in> \<Phi>) xs \<and> (set xs |--- y)"

lemmas "__deduction_weaken" =
  BasicSequentCalculus_weak.deduction_weaken_primitive
lemmas "__derivable_assum" =
  BasicSequentCalculus_weak.derivable_assum_primitive
lemmas "__deduction_subst1" =
  BasicSequentCalculus_subst1.deduction_subst1_primitive
lemmas "__deduction_subst" =
  BasicSequentCalculus_subst.deduction_subst_primitive
lemmas "__derivable_finite_witnessed" =
  BasicSequentCalculus_fw.derivable_finite_witnessed_primitive

lemma Subst1FiniteWitness2Subst:
  fixes derivable (infix "|---" 40)
  assumes W: "BasicSequentCalculus_weak derivable"
    and S1: "BasicSequentCalculus_subst1 derivable"
    and FW: "BasicSequentCalculus_fw derivable"
  shows "BasicSequentCalculus_subst derivable"
proof -
  interpret W: BasicSequentCalculus_weak derivable by fact
  interpret S1: BasicSequentCalculus_subst1 derivable by fact
  interpret FW: BasicSequentCalculus_fw derivable by fact
  have weaken: "Derivable.DeductionWeaken derivable"
    unfolding Derivable.DeductionWeaken_def by (blast intro: W.deduction_weaken_primitive)
  have finite: "Derivable.DerivableFiniteWitnessed derivable"
    unfolding Derivable.DerivableFiniteWitnessed_def
    by (blast intro: FW.derivable_finite_witnessed_primitive)
  have contextual: "Derivable.ContextualDerivableFiniteWitnessed derivable"
    by (rule Derivable.DeductionWeaken_DerivableFiniteWitnessed_2_ContextualDerivableFiniteWitnessed
        [OF weaken finite])
  have subst1: "Derivable.DeductionSubst1 derivable"
    unfolding Derivable.DeductionSubst1_def by (blast intro: S1.deduction_subst1_primitive)
  have subst: "Derivable.DeductionSubst derivable"
    by (rule Derivable.DeductionWeaken_ContextualDerivableFiniteWitnessed_DeductionSubst1_2_DeductionSubst
        [OF weaken contextual subst1])
  show ?thesis
  proof
    fix \<Phi> \<Psi> y
    assume each: "\<And>x. x \<in> \<Psi> \<Longrightarrow> (\<Phi> |--- x)"
      and d: "(\<Phi> \<union> \<Psi>) |--- y"
    show "\<Phi> |--- y"
      using subst each d unfolding Derivable.DeductionSubst_def by blast
  qed
qed

end
