theory Deduction
  imports "./TheoryOfSeparationAxioms"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/ProofTheory/Deduction.v
  Rocq SHA-256: 897382A2DDD77DB9338B7007BD3F00D757F6B9CBEE7C809ADCAAFCB313FD6409
  Lean: Lean/unifysl/Unifysl/SeparationLogic/ProofTheory/Deduction.lean
  Lean SHA-256: DF33D96B9A3F20158915CF74DDB2D8C9A8115FB6F265451F188F09DCDD19644E
\<close>

context
  fixes derivable1 impp provable
  assumes DP: "Derivable1FromProvable impp provable derivable1"
begin
notation derivable1 (infix "|--" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation DP: Derivable1FromProvable impp provable derivable1 by fact

lemma SepconDeduction2SepconAxiomatization_sepconAX:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes D: "SepconDeduction sepcon derivable1"
  shows "SepconAxiomatization impp sepcon provable"
proof -
  interpret D: SepconDeduction sepcon derivable1 by fact
  show ?thesis
  proof
    fix x y
    show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p (y \<star>\<^sub>p x))"
      using D.derivable1_sepcon_comm unfolding DP.derivable1_provable .
  next
    fix x y z
    show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
      using D.derivable1_sepcon_assoc1 unfolding DP.derivable1_provable .
  next
    fix x1 x2 y1 y2
    assume xx: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)" and yy: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
    have dx: "x1 |-- x2" using xx unfolding DP.derivable1_provable .
    have dy: "y1 |-- y2" using yy unfolding DP.derivable1_provable .
    have "(x1 \<star>\<^sub>p y1) |-- (x2 \<star>\<^sub>p y2)"
      by (rule D.derivable1_sepcon_mono[OF dx dy])
    then show "\<turnstile>\<^sub>p ((x1 \<star>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 \<star>\<^sub>p y2))"
      unfolding DP.derivable1_provable .
  qed
qed

lemma Deduction2Axiomatization_sepcon_orp_AX:
  assumes D: "SepconOrDeduction orp sepcon derivable1"
  shows "SepconOrAxiomatization impp orp sepcon provable"
proof -
  interpret D: SepconOrDeduction orp sepcon derivable1 by fact
  show ?thesis by standard
    (use D.derivable1_orp_sepcon_l in \<open>simp add: DP.derivable1_provable\<close>)
qed

lemma Deduction2Axiomatization_sepcon_falsep_AX:
  assumes D: "SepconFalseDeduction falsep sepcon derivable1"
  shows "SepconFalseAxiomatization impp falsep sepcon provable"
proof -
  interpret D: SepconFalseDeduction falsep sepcon derivable1 by fact
  show ?thesis by standard
    (use D.derivable1_falsep_sepcon_l in \<open>simp add: DP.derivable1_provable\<close>)
qed

lemma Deduction2Axiomatization_esGamma:
  assumes D: "ExtSeparationLogicDeduction truep sepcon derivable1"
  shows "ExtSeparationLogic impp truep sepcon provable"
proof -
  interpret D: ExtSeparationLogicDeduction truep sepcon derivable1 by fact
  show ?thesis by standard
    (use D.derivable1_sepcon_truep_r in \<open>simp add: DP.derivable1_provable\<close>)
qed

lemma Deduction2Axiomatization_gcsAX:
  assumes D: "GarbageCollectSeparationLogicDeduction sepcon derivable1"
  shows "GarbageCollectSeparationLogic impp sepcon provable"
proof -
  interpret D: GarbageCollectSeparationLogicDeduction sepcon derivable1 by fact
  show ?thesis by standard
    (use D.derivable1_sepcon_elim1 in \<open>simp add: DP.derivable1_provable\<close>)
qed

register_conversion reg_Deduction2Axiomatization_sepcon_orpAX D12P_reg_token 10 sepcon_orp_AX Deduction2Axiomatization_sepcon_orp_AX

register_conversion reg_Deduction2Axiomatization_sepcon_falsep_AX D12P_reg_token 11 sepcon_false_AX Deduction2Axiomatization_sepcon_falsep_AX

register_conversion reg_Deduction2Axiomatization_gcsAX D12P_reg_token 12 gcsGamma Deduction2Axiomatization_gcsAX

lemma Deduction2Axiomatization_empAX:
  assumes D: "EmpDeduction sepcon emp derivable1"
  shows "EmpAxiomatization impp sepcon emp provable"
proof -
  interpret D: EmpDeduction sepcon emp derivable1 by fact
  show ?thesis by standard
    (use D.derivable1_sepcon_emp_l in \<open>simp add: DP.derivable1_provable\<close>,
     use D.derivable1_sepcon_emp_r in \<open>simp add: DP.derivable1_provable\<close>)
qed

lemma Deduction2Axiomatization_desGamma:
  assumes D: "DupEmpSeparationLogicDeduction andp sepcon emp derivable1"
  shows "DupEmpSeparationLogic impp andp sepcon emp provable"
proof -
  interpret D: DupEmpSeparationLogicDeduction andp sepcon emp derivable1 by fact
  show ?thesis by standard
    (use D.derivable1_emp_dup in \<open>simp add: DP.derivable1_provable\<close>)
qed

lemma Deduction2Axiomatization_nssGamma:
  assumes D: "NonsplitEmpSeparationLogicDeduction andp truep sepcon emp derivable1"
  shows "NonsplitEmpSeparationLogic impp andp truep sepcon emp provable"
proof -
  interpret D: NonsplitEmpSeparationLogicDeduction andp truep sepcon emp derivable1 by fact
  show ?thesis by standard
    (use D.derivable1_sepcon_truep_andp_emp_l in \<open>simp add: DP.derivable1_provable\<close>)
qed

register_conversion reg_Deduction2Axiomatization_nssGamma D12P_reg_token 13 nssGamma Deduction2Axiomatization_nssGamma

register_conversion reg_Deduction2Axiomatization_empAX D12P_reg_token 14 empAx Deduction2Axiomatization_empAX

lemma WandDeduction2WandAxiomatization_wandAX:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
    and wand (infixr "-\<star>\<^sub>p" 55)
  assumes D: "WandDeduction sepcon wand derivable1"
  shows "WandAxiomatization impp sepcon wand provable"
proof -
  interpret D: WandDeduction sepcon wand derivable1 by fact
  show ?thesis
  proof
    fix x y z
    show "(\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p z)) \<longleftrightarrow>
      (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y -\<star>\<^sub>p z)))"
      using D.derivable1s_wand_sepcon_adjoint
      unfolding DP.derivable1_provable .
  qed
qed

register_conversion reg_WandDeduction1WandAxiomatization D12P_reg_token 15 wandAX WandDeduction2WandAxiomatization_wandAX

register_conversion reg_SepconDeduction2SepconAxiomatization D12P_reg_token 16 SAx SepconDeduction2SepconAxiomatization_sepconAX

end

locale SepconMonoDeduction =
  SepconLanguage sepcon + Derivable1 derivable1
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes "__provable_sepcon_mono":
    "\<And>x1 x2 y1 y2. (x1 |-- x2) \<Longrightarrow> (y1 |-- y2) \<Longrightarrow>
      ((x1 \<star>\<^sub>p y1) |-- (x2 \<star>\<^sub>p y2))"

locale SepconDeduction_weak =
  SepconLanguage sepcon + Derivable1 derivable1
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes "__provable_sepcon_comm_impp":
      "\<And>x y. ((x \<star>\<^sub>p y) |-- (y \<star>\<^sub>p x))"
    and "__provable_sepcon_assoc1":
      "\<And>x y z. ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"

locale SepconLogicEquiv_weak_iffp =
  SepconLanguage sepcon + LogicEquiv logic_equiv
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_sepcon_comm:
      "\<And>x y. ((x \<star>\<^sub>p y) --||-- (y \<star>\<^sub>p x))"
    and logic_equiv_sepcon_assoc:
      "\<And>x y z. ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) --||-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"

locale EmpLogicEquiv_iffp =
  SepconLanguage sepcon + EmpLanguage emp + LogicEquiv logic_equiv
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: 'e
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_sepcon_emp: "\<And>x. ((x \<star>\<^sub>p emp) --||-- x)"

lemma SepconDeductionWeak2SepconDeduction:
  assumes W: "SepconDeduction_weak sepcon derivable1"
    and M: "SepconMonoDeduction sepcon derivable1"
  shows "SepconDeduction sepcon derivable1"
proof -
  interpret W: SepconDeduction_weak sepcon derivable1 by fact
  interpret M: SepconMonoDeduction sepcon derivable1 by fact
  show ?thesis by standard
    (rule "W.__provable_sepcon_comm_impp",
     rule "W.__provable_sepcon_assoc1",
     rule "M.__provable_sepcon_mono")
qed

context
  fixes derivable1 impp provable
  assumes DP: "Derivable1FromProvable impp provable derivable1"
begin
notation derivable1 (infix "|--" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation DP: Derivable1FromProvable impp provable derivable1 by fact

lemma SepconDeduction_weak2SepconAxiomatization_weak:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes W: "SepconDeduction_weak sepcon derivable1"
  shows "SepconAxiomatization_weak impp sepcon provable"
proof -
  interpret W: SepconDeduction_weak sepcon derivable1 by fact
  show ?thesis
  proof
    fix x y
    show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p (y \<star>\<^sub>p x))"
      using "W.__provable_sepcon_comm_impp"
      unfolding DP.derivable1_provable .
  next
    fix x y z
    show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
      using "W.__provable_sepcon_assoc1"
      unfolding DP.derivable1_provable .
  qed
qed

register_conversion reg_SepconDeduction_weak2SepconAxiomatization_weak D12P_reg_token 17 sepconAX SepconDeduction_weak2SepconAxiomatization_weak

lemma SepconLogicEquiv_weak_iffp2SepconAxiomatization_weak_iffp:
  fixes iffp (infix "<-->" 50)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes PD: "ProvableFromDerivable1 impp provable derivable1"
    and B: "BasicDeduction derivable1"
    and A: "AndDeduction andp derivable1"
    and Adj: "ImpAndAdjointDeduction impp andp derivable1"
    and ID: "IffDeduction impp iffp derivable1"
    and ED: "EquivDerivable1 derivable1 logic_equiv"
    and E: "SepconLogicEquiv_weak_iffp sepcon logic_equiv"
  shows "SepconAxiomatization_weak_iffp iffp sepcon provable"
proof -
  interpret ED: EquivDerivable1 derivable1 logic_equiv by fact
  interpret E: SepconLogicEquiv_weak_iffp sepcon logic_equiv by fact
  have Min: "MinimumAxiomatization impp provable"
    by (rule Deduction2Axiomatization_minAX[OF PD B A Adj])
  have IA: "IffAxiomatization impp iffp provable"
    by (rule Deduction2Axiomatization_iffpAX[OF DP ID])
  show ?thesis
  proof
    fix x y
    from E.logic_equiv_sepcon_comm
    have d1: "(x \<star>\<^sub>p y) |-- (y \<star>\<^sub>p x)"
      and d2: "(y \<star>\<^sub>p x) |-- (x \<star>\<^sub>p y)"
      unfolding ED.logic_equiv_derivable1 by auto
    have p1: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p (y \<star>\<^sub>p x))"
      using d1 unfolding DP.derivable1_provable .
    have p2: "\<turnstile>\<^sub>p ((y \<star>\<^sub>p x) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p y))"
      using d2 unfolding DP.derivable1_provable .
    show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) <--> (y \<star>\<^sub>p x))"
      by (rule provables_iffp_intros[OF Min IA p1 p2])
  next
    fix x y z
    from E.logic_equiv_sepcon_assoc
    have d1: "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
      and d2: "((x \<star>\<^sub>p y) \<star>\<^sub>p z) |-- (x \<star>\<^sub>p (y \<star>\<^sub>p z))"
      unfolding ED.logic_equiv_derivable1 by auto
    have p1: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
      using d1 unfolding DP.derivable1_provable .
    have p2: "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p z)))"
      using d2 unfolding DP.derivable1_provable .
    show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) <--> ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
      by (rule provables_iffp_intros[OF Min IA p1 p2])
  qed
qed

register_conversion reg_SepconLogicEquiv_weak_iffp2SepconAxiomatization_weak_iffp D12P_reg_token 18 sepcon_weak_iffp SepconLogicEquiv_weak_iffp2SepconAxiomatization_weak_iffp

lemma EmpLogicEquiv_iffp2EmpAxiomatization_iffp:
  fixes iffp (infix "<-->" 50)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes PD: "ProvableFromDerivable1 impp provable derivable1"
    and B: "BasicDeduction derivable1"
    and A: "AndDeduction andp derivable1"
    and Adj: "ImpAndAdjointDeduction impp andp derivable1"
    and ID: "IffDeduction impp iffp derivable1"
    and ED: "EquivDerivable1 derivable1 logic_equiv"
    and E: "EmpLogicEquiv_iffp sepcon emp logic_equiv"
  shows "EmpAxiomatization_iffp iffp sepcon emp provable"
proof -
  interpret ED: EquivDerivable1 derivable1 logic_equiv by fact
  interpret E: EmpLogicEquiv_iffp sepcon emp logic_equiv by fact
  have Min: "MinimumAxiomatization impp provable"
    by (rule Deduction2Axiomatization_minAX[OF PD B A Adj])
  have IA: "IffAxiomatization impp iffp provable"
    by (rule Deduction2Axiomatization_iffpAX[OF DP ID])
  show ?thesis
  proof
    fix x
    from E.logic_equiv_sepcon_emp
    have d1: "(x \<star>\<^sub>p emp) |-- x" and d2: "x |-- (x \<star>\<^sub>p emp)"
      unfolding ED.logic_equiv_derivable1 by auto
    have p1: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p emp) \<longrightarrow>\<^sub>p x)"
      using d1 unfolding DP.derivable1_provable .
    have p2: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x \<star>\<^sub>p emp))"
      using d2 unfolding DP.derivable1_provable .
    show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p emp) <--> x)"
      by (rule provables_iffp_intros[OF Min IA p1 p2])
  qed
qed

register_conversion reg_EmpLogicEquiv_iffp2EmpAxiomatization_iffp D12P_reg_token 19 empAX_iffp EmpLogicEquiv_iffp2EmpAxiomatization_iffp

end

lemma Adj2SepconMono:
  assumes B: "BasicDeduction derivable1"
    and W: "SepconDeduction_weak sepcon derivable1"
    and WD: "WandDeduction sepcon wand derivable1"
  shows "SepconMonoDeduction sepcon derivable1"
proof -
  interpret W: SepconDeduction_weak sepcon derivable1 by fact
  have C: "ProofTheoryPatternsD1.Commutativity derivable1 sepcon"
    by standard (rule "W.__provable_sepcon_comm_impp")
  have Adj: "ProofTheoryPatternsD1.Adjointness derivable1 sepcon wand"
    by (rule derivable1_wand_sepcon_Adj[OF WD])
  have M: "ProofTheoryPatternsD1.Monotonicity derivable1 sepcon"
    by (rule ProofTheoryPatternsD1.Adjoint2Mono[OF B Adj C])
  interpret M: ProofTheoryPatternsD1.Monotonicity derivable1 sepcon by fact
  show ?thesis by standard (rule M.prodp_mono)
qed

lemma SepconLogicEquivWeakIff2SepconDeductionWeak:
  fixes derivable1 (infix "|--" 40)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes ED: "EquivDerivable1 derivable1 logic_equiv"
    and E: "SepconLogicEquiv_weak_iffp sepcon logic_equiv"
  shows "SepconDeduction_weak sepcon derivable1"
proof -
  interpret ED: EquivDerivable1 derivable1 logic_equiv by fact
  interpret E: SepconLogicEquiv_weak_iffp sepcon logic_equiv by fact
  show ?thesis
  proof
    fix x y
    show "(x \<star>\<^sub>p y) |-- (y \<star>\<^sub>p x)"
      using E.logic_equiv_sepcon_comm
      unfolding ED.logic_equiv_derivable1 by blast
  next
    fix x y z
    show "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
      using E.logic_equiv_sepcon_assoc
      unfolding ED.logic_equiv_derivable1 by blast
  qed
qed

lemma Adj2SepconOrD:
  assumes B: "BasicDeduction derivable1"
    and O: "OrDeduction orp derivable1"
    and W: "WandDeduction sepcon wand derivable1"
  shows "SepconOrDeduction orp sepcon derivable1"
proof -
  have Adj: "ProofTheoryPatternsD1.Adjointness derivable1 sepcon wand"
    by (rule derivable1_wand_sepcon_Adj[OF W])
  have D: "ProofTheoryPatternsD1.RightDistr derivable1 sepcon orp"
    by (rule D1.Adjoint2RDistr[OF B O Adj])
  show ?thesis by standard
    (rule ProofTheoryPatternsD1.RightDistr.right_distr1[OF D])
qed

lemma Adj2SepconFalse:
  fixes derivable1 (infix "|--" 40)
    and falsep ("FF")
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes F: "FalseDeduction falsep derivable1"
    and W: "WandDeduction sepcon wand derivable1"
  shows "SepconFalseDeduction falsep sepcon derivable1"
proof -
  interpret F: FalseDeduction falsep derivable1 by fact
  interpret W: WandDeduction sepcon wand derivable1 by fact
  show ?thesis
  proof
    fix x
    show "(FF \<star>\<^sub>p x) |-- FF"
      using W.derivable1s_wand_sepcon_adjoint F.derivable1_falsep_elim by blast
  qed
qed

context
  fixes derivable1 logic_equiv
  assumes ED: "EquivDerivable1 derivable1 logic_equiv"
begin
notation derivable1 (infix "|--" 40)
notation logic_equiv (infix "--||--" 39)

interpretation ED: EquivDerivable1 derivable1 logic_equiv by fact

lemma EmpLogicEquivIff2EmpDeduction:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes E: "EmpLogicEquiv_iffp sepcon emp logic_equiv"
  shows "EmpDeduction sepcon emp derivable1"
proof -
  interpret E: EmpLogicEquiv_iffp sepcon emp logic_equiv by fact
  show ?thesis
  proof
    fix x
    show "(x \<star>\<^sub>p emp) |-- x"
      using E.logic_equiv_sepcon_emp
      unfolding ED.logic_equiv_derivable1 by blast
  next
    fix x
    show "x |-- (x \<star>\<^sub>p emp)"
      using E.logic_equiv_sepcon_emp
      unfolding ED.logic_equiv_derivable1 by blast
  qed
qed

lemma Deduction2LogicEquiv_sepconE:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
  shows "SepconLogicEquiv_weak_iffp sepcon logic_equiv"
proof -
  interpret S: SepconDeduction sepcon derivable1 by fact
  show ?thesis
  proof
    fix x y
    show "(x \<star>\<^sub>p y) --||-- (y \<star>\<^sub>p x)"
      unfolding ED.logic_equiv_derivable1
      by (rule conjI; rule S.derivable1_sepcon_comm)
  next
    fix x y z
    show "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) --||-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
      unfolding ED.logic_equiv_derivable1
      by (rule conjI[OF S.derivable1_sepcon_assoc1
            derivable1_sepcon_assoc2[OF B S]])
  qed
qed

lemma Deduction2LogicEquiv_empE:
  assumes E: "EmpDeduction sepcon emp derivable1"
  shows "EmpLogicEquiv_iffp sepcon emp logic_equiv"
proof -
  interpret E: EmpDeduction sepcon emp derivable1 by fact
  show ?thesis by standard
    (simp add: ED.logic_equiv_derivable1
      E.derivable1_sepcon_emp_l E.derivable1_sepcon_emp_r)
qed

lemma logic_equiv_sepcon_swap:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
  shows "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) --||-- (y \<star>\<^sub>p (x \<star>\<^sub>p z))"
proof -
  interpret B: BasicDeduction derivable1 by fact
  interpret S: SepconDeduction sepcon derivable1 by fact
  have forward: "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- (y \<star>\<^sub>p (x \<star>\<^sub>p z))"
  proof -
    have one: "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
      by (rule S.derivable1_sepcon_assoc1)
    have two: "((x \<star>\<^sub>p y) \<star>\<^sub>p z) |-- ((y \<star>\<^sub>p x) \<star>\<^sub>p z)"
      by (rule S.derivable1_sepcon_mono[OF S.derivable1_sepcon_comm B.derivable1_refl])
    have three: "((y \<star>\<^sub>p x) \<star>\<^sub>p z) |-- (y \<star>\<^sub>p (x \<star>\<^sub>p z))"
      by (rule derivable1_sepcon_assoc2[OF B S])
    show ?thesis by (rule B.derivable1_trans[OF B.derivable1_trans[OF one two] three])
  qed
  have backward: "(y \<star>\<^sub>p (x \<star>\<^sub>p z)) |-- (x \<star>\<^sub>p (y \<star>\<^sub>p z))"
  proof -
    have one: "(y \<star>\<^sub>p (x \<star>\<^sub>p z)) |-- ((y \<star>\<^sub>p x) \<star>\<^sub>p z)"
      by (rule S.derivable1_sepcon_assoc1)
    have two: "((y \<star>\<^sub>p x) \<star>\<^sub>p z) |-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
      by (rule S.derivable1_sepcon_mono[OF S.derivable1_sepcon_comm B.derivable1_refl])
    have three: "((x \<star>\<^sub>p y) \<star>\<^sub>p z) |-- (x \<star>\<^sub>p (y \<star>\<^sub>p z))"
      by (rule derivable1_sepcon_assoc2[OF B S])
    show ?thesis by (rule B.derivable1_trans[OF B.derivable1_trans[OF one two] three])
  qed
  show ?thesis unfolding EquivDerivable1.logic_equiv_derivable1[OF ED]
    by (rule conjI[OF forward backward])
qed

end


end
