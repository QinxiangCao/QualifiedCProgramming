theory MinimumTheoryOfSequentCalculus
  imports
    "../../GeneralLogic/ProofTheory/TheoryOfSequentCalculus"
    "../Syntax"
begin

text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/ProofTheory/TheoryOfSequentCalculus.v
  Rocq SHA-256: E5D0E98DD994EF240627211B7E2BDA10AF1F684893E9BA554427720BB0F8D963
  Lean: Lean/unifysl/Unifysl/MinimumLogic/ProofTheory/TheoryOfSequentCalculus.lean
  Lean SHA-256: A560CDC6112C7D88669395DABA8A15C330B867DD72B8CBD1826F312882F3C1A4
\<close>

text \<open>The source's explicit Derivable dictionary is represented by its
  function value. The implicit MinimumLanguage operation is also selectable.
  These properties share parameters, but introduce no new reusable interface.\<close>

context
  fixes derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool"
    and impp :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> 'e expr"
begin
notation derivable (infix "|---" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)


interpretation D: Derivable derivable by unfold_locales

definition DeductionMP :: bool where
  "DeductionMP \<longleftrightarrow>
    (\<forall>\<Phi> x y. (\<Phi> |--- x) \<longrightarrow> (\<Phi> |--- (x \<longrightarrow>\<^sub>p y)) \<longrightarrow>
      (\<Phi> |--- y))"

definition DeductionImpIntro :: bool where
  "DeductionImpIntro \<longleftrightarrow>
    (\<forall>\<Phi> x y. ((insert x \<Phi>) |--- y) \<longrightarrow> (\<Phi> |--- (x \<longrightarrow>\<^sub>p y)))"

definition DeductionImpElim :: bool where
  "DeductionImpElim \<longleftrightarrow>
    (\<forall>\<Phi> x y. (\<Phi> |--- (x \<longrightarrow>\<^sub>p y)) \<longrightarrow> ((insert x \<Phi>) |--- y))"

lemma DeductionMP_DerivableAssu_DeductionWeaken_2_DeductionImpElim:
  assumes MP: "DeductionMP"
    and A: "D.DerivableAssu"
    and W: "D.DeductionWeaken"
  shows "DeductionImpElim"
proof (unfold DeductionImpElim_def, intro allI impI)
  fix \<Phi> x y
  assume imp: "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)"
  have dx: "(insert x \<Phi>) |--- x"
    using A unfolding D.DerivableAssu_def by simp
  have di: "(insert x \<Phi>) |--- (x \<longrightarrow>\<^sub>p y)"
    using W imp unfolding D.DeductionWeaken_def by blast
  show "(insert x \<Phi>) |--- y"
    using MP dx di unfolding DeductionMP_def by blast
qed

lemma DeductionImpIntro_DeductionMP_2_DeductionSubst1:
  assumes I: "DeductionImpIntro"
    and MP: "DeductionMP"
  shows "D.DeductionSubst1"
proof (unfold D.DeductionSubst1_def, intro allI impI)
  fix \<Phi> x y
  assume dx: "\<Phi> |--- x" and dy: "(insert x \<Phi>) |--- y"
  have imp: "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)"
    using I dy unfolding DeductionImpIntro_def by blast
  show "\<Phi> |--- y" using MP dx imp unfolding DeductionMP_def by blast
qed

lemma DeductionImpElim_DeductionSubst1_2_DeductionMP:
  assumes E: "DeductionImpElim"
    and S: "D.DeductionSubst1"
  shows "DeductionMP"
proof (unfold DeductionMP_def, intro allI impI)
  fix \<Phi> x y
  assume dx: "\<Phi> |--- x" and imp: "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)"
  have dy: "(insert x \<Phi>) |--- y"
    using E imp unfolding DeductionImpElim_def by blast
  show "\<Phi> |--- y" using S dx dy unfolding D.DeductionSubst1_def by blast
qed

end

end
