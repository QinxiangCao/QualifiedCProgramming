theory PropositionalSound_Classical_Trivial
  imports
    "../../MinimumLogic/Sound/Sound_Classical_Trivial"
    "../Semantics/PropositionalTrivial"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/Sound/Sound_Classical_Trivial.v
  Rocq SHA-256: 131C4CE830AB258683F450A9562B2A77BEE7A7C2BABAC3B9D82C754F2DCEFDBB
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/Sound/Sound_Classical_Trivial.lean
  Lean SHA-256: 5C7BFF623BE4656BDE3BB7E1BC78612664F9E9FF547AB64C52CF7E52576D8CA7

  The source basename collides with MinimumLogic/Sound/Sound_Classical_Trivial
  in PredicatePropositionalLogic's import context.  Only the Isabelle theory
  basename is qualified.  HOL's classical propositional meta-logic matches
  the explicit Coq.Logic.Classical_Prop import in this source file.
\<close>

context Base.Semantics
begin

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and negp :: "'e \<Rightarrow> 'e"
    and falsep :: 'e
begin
notation falsep ("FF")

notation andp (infixl "&&" 65)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation negp ("~~ _" [70] 70)
notation orp (infixl "||" 60)


context
  assumes M: "TrivialMinimumSemantics impp denotation"
begin
interpretation M: TrivialMinimumSemantics impp denotation by fact

lemma sound_andp_intros:
  assumes A: "AndSemantics denotation andp"
  shows "m |= (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x && y)))"
proof -
  show ?thesis by (simp only: M.sat_impp AndSemantics.sat_andp[OF A]; blast)
qed

lemma sound_provable_andp_elim1:
  assumes A: "AndSemantics denotation andp"
  shows "m |= ((x && y) \<longrightarrow>\<^sub>p x)"
proof -
  show ?thesis by (simp only: M.sat_impp AndSemantics.sat_andp[OF A]; blast)
qed

lemma sound_provable_andp_elim2:
  assumes A: "AndSemantics denotation andp"
  shows "m |= ((x && y) \<longrightarrow>\<^sub>p y)"
proof -
  show ?thesis by (simp only: M.sat_impp AndSemantics.sat_andp[OF A]; blast)
qed

lemma sound_provable_orp_intros1:
  assumes O: "OrSemantics denotation orp"
  shows "m |= (x \<longrightarrow>\<^sub>p (x || y))"
proof -
  show ?thesis by (simp only: M.sat_impp OrSemantics.sat_orp[OF O]; blast)
qed

lemma sound_provable_orp_intros2:
  assumes O: "OrSemantics denotation orp"
  shows "m |= (y \<longrightarrow>\<^sub>p (x || y))"
proof -
  show ?thesis by (simp only: M.sat_impp OrSemantics.sat_orp[OF O]; blast)
qed

lemma sound_provable_orp_elim:
  assumes O: "OrSemantics denotation orp"
  shows "m |= ((x \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p z)))"
proof -
  show ?thesis by (simp only: M.sat_impp OrSemantics.sat_orp[OF O]; blast)
qed

lemma sound_provable_falsep_elim:
  assumes F: "FalseSemantics denotation falsep"
  shows "m |= ((FF) \<longrightarrow>\<^sub>p x)"
proof -
  show ?thesis by (simp only: M.sat_impp FalseSemantics.sat_falsep[OF F]; blast)
qed

end

lemma sound_excluded_middle:
  assumes O: "OrSemantics denotation orp"
    and N: "NegSemantics denotation negp"
  shows "m |= (x || (~~ x))"
  by (simp only: OrSemantics.sat_orp[OF O]
      NegSemantics.sat_negp[OF N]; blast)

context
  assumes M: "TrivialMinimumSemantics impp denotation"
begin
interpretation M: TrivialMinimumSemantics impp denotation by fact

lemma sound_by_contradiction:
  assumes N: "NegSemantics denotation negp"
  shows "m |= (((~~ x) \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p (~~ y)) \<longrightarrow>\<^sub>p x))"
proof -
  show ?thesis
    by (simp only: M.sat_impp NegSemantics.sat_negp[OF N]; blast)
qed

lemma sound_provable_peirce_law:
  shows "m |= (((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x)"
proof -
  show ?thesis by (simp only: M.sat_impp; blast)
qed

end

end

end

end
