theory TheoryOfJudgement
  imports "./RewriteClass"
begin

text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/ProofTheory/TheoryOfJudgement.v
  Rocq SHA-256: B5523C05F6EBE0CA510216C1F8BDC8E5E77139DF6CDD32A299CBF3AF8295D09F
  Lean: Lean/unifysl/Unifysl/MinimumLogic/ProofTheory/TheoryOfJudgement.lean
  Lean SHA-256: 6EBF1453785E3CACD8D33F27724FD0B369F2628EDFA5525393FA7494B020045B
\<close>

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool"
  assumes AX: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


interpretation AX: MinimumAxiomatization impp provable by fact

context
  fixes derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes DP: "Derivable1FromProvable impp provable derivable1"
begin
notation derivable1 (infix "|--" 40)

interpretation DP: Derivable1FromProvable impp provable derivable1 by fact

lemma Axiomatization2Deduction_bD:
  shows "BasicDeduction derivable1"
proof -
  show ?thesis
  proof
    fix x
    show "x |-- x" using DP.derivable1_provable AX.provable_impp_refl by blast
  next
    fix x y z
    assume xy: "x |-- y" and yz: "y |-- z"
    have pxy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" using xy DP.derivable1_provable by blast
    have pyz: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p z)" using yz DP.derivable1_provable by blast
    have "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)" by (rule AX.aux_minimun_rule02[OF pxy pyz])
    then show "x |-- z" using DP.derivable1_provable by blast
  qed
qed

lemma Axiomatization2Deduction_GammaPD1:
  shows "ProvableFromDerivable1 impp provable derivable1"
proof -
  show ?thesis
  proof
    fix x
    show "(\<turnstile>\<^sub>p x) \<longleftrightarrow> ((x \<longrightarrow>\<^sub>p x) |-- x)"
    proof
      assume px: "\<turnstile>\<^sub>p x"
      have "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x)" by (rule AX.aux_minimun_rule00[OF px])
      then show "(x \<longrightarrow>\<^sub>p x) |-- x" using DP.derivable1_provable by blast
    next
      assume d: "(x \<longrightarrow>\<^sub>p x) |-- x"
      have p: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x)" using d DP.derivable1_provable by blast
      show "\<turnstile>\<^sub>p x"
        by (rule AX.provables_modus_ponens[OF p
            AX.provable_impp_refl])
    qed
  qed
qed

lemma Axiomatization2Deduction_minD:
  shows "MinimumDeduction impp derivable1"
proof -
  show ?thesis
  proof
    fix x y z
    assume xyz: "x |-- (y \<longrightarrow>\<^sub>p z)" and xy: "x |-- y"
    have pxyz: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))"
      using xyz DP.derivable1_provable by blast
    have pxy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" using xy DP.derivable1_provable by blast
    have step: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))"
      by (rule AX.provables_modus_ponens[OF AX.provable_axiom2 pxyz])
    have "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)" by (rule AX.provables_modus_ponens[OF step pxy])
    then show "x |-- z" using DP.derivable1_provable by blast
  next
    fix x y z
    assume hz: "(x \<longrightarrow>\<^sub>p y) |-- z"
    have h: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p z)" using hz DP.derivable1_provable by blast
    have lift: "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))"
      by (rule AX.aux_minimun_rule01[OF h])
    have prefix: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)))"
      by (rule AX.aux_minimun_rule00[OF AX.provable_axiom1])
    have "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))"
      by (rule AX.aux_minimun_rule02[OF prefix lift])
    then show "x |-- (y \<longrightarrow>\<^sub>p z)" using DP.derivable1_provable by blast
  next
    fix x y
    have "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p y))"
      by (rule AX.aux_minimun_rule00[OF AX.provable_impp_refl])
    then show "x |-- (y \<longrightarrow>\<^sub>p y)" using DP.derivable1_provable by blast
  next
    fix x y
    show "x |-- (y \<longrightarrow>\<^sub>p x)"
      using AX.provable_axiom1 DP.derivable1_provable by blast
  next
    fix x y z
    show "(x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) |-- ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))"
      using AX.provable_axiom2 DP.derivable1_provable by blast
  qed
qed

end

context
  fixes logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes EP: "EquivProvable impp provable logic_equiv"
begin
notation logic_equiv (infix "--||--" 39)


interpretation EP: EquivProvable impp provable logic_equiv by fact

lemma Axiomatization2Equiv_bE:
  shows "BasicLogicEquiv logic_equiv"
proof -
  show ?thesis
  proof
    fix x
    show "x --||-- x"
      using EP.logic_equiv_provable AX.provable_impp_refl by blast
  next
    fix x y
    show "(x --||-- y) \<Longrightarrow> (y --||-- x)"
      using EP.logic_equiv_provable by blast
  next
    fix x y z
    assume xy: "x --||-- y" and yz: "y --||-- z"
    from xy have pxy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" and pyx: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)"
      using EP.logic_equiv_provable by blast+
    from yz have pyz: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p z)" and pzy: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p y)"
      using EP.logic_equiv_provable by blast+
    have pxz: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)" by (rule AX.aux_minimun_rule02[OF pxy pyz])
    have pzx: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p x)" by (rule AX.aux_minimun_rule02[OF pzy pyx])
    show "x --||-- z" using EP.logic_equiv_provable pxz pzx by blast
  qed
qed

end

end

end
