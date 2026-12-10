theory TheoryOfPropositionalConnectives
  imports
    "./Classical"
    "../../MinimumLogic/ProofTheory/ProofTheoryPatterns"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/ProofTheory/TheoryOfPropositionalConnectives.v
  Rocq SHA-256: 850A7DFD830FF42839C4E615A96CE4B723E43E735A55995C64E7966063A2737A
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/ProofTheory/TheoryOfPropositionalConnectives.lean
  Lean SHA-256: 51DCB6D03C65920E70DEA02B3DEF569610DE9636C7677CD7CA447EB914E5F282
\<close>

locale AndDefinition_Or_Neg =
  AndLanguage andp + OrLanguage orp + NegLanguage negp
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and negp :: "'e \<Rightarrow> 'e" +
  assumes orp_negp2andp: "\<And>x y. (x && y) = (~~ ((~~ x) || (~~ y)))"

locale IffDefinition_And_Imp =
  IffLanguage iffp + AndLanguage andp + MinimumLanguage impp
  for iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes andp_impp2iffp: "\<And>x y. (x <--> y) = ((x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x))"

locale TrueDefinition_False_Imp =
  TrueLanguage truep + FalseLanguage falsep + MinimumLanguage impp
  for truep :: 'e and falsep :: 'e and impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes falsep_impp2truep: "TT = (FF \<longrightarrow>\<^sub>p FF)"

locale NegDefinition_False_Imp =
  NegLanguage negp + FalseLanguage falsep + MinimumLanguage impp
  for negp :: "'e \<Rightarrow> 'e" and falsep :: 'e and impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes falsep_impp2negp: "\<And>x. (~~ x) = (x \<longrightarrow>\<^sub>p FF)"

locale OrDefinition_Imp_Neg =
  OrLanguage orp + NegLanguage negp + MinimumLanguage impp
  for orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and negp :: "'e \<Rightarrow> 'e"
    and impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes impp_negp2orp: "\<And>x y. (x || y) = ((~~ x) \<longrightarrow>\<^sub>p y)"

locale TrueDefinition_Imp_Self =
  TrueLanguage truep + MinimumLanguage impp
  for truep :: 'e and impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes impp_self2truep: "\<exists>x. TT = (x \<longrightarrow>\<^sub>p x)"

locale TrueDefinition_Neg_False =
  TrueLanguage truep + FalseLanguage falsep + NegLanguage negp
  for truep :: 'e and falsep :: 'e and negp :: "'e \<Rightarrow> 'e" +
  assumes negp_falsep2truep: "TT = (~~ FF)"

locale FalseDefinition_Neg_True =
  FalseLanguage falsep + TrueLanguage truep + NegLanguage negp
  for falsep :: 'e and truep :: 'e and negp :: "'e \<Rightarrow> 'e" +
  assumes negp_truep2falsep: "FF = (~~ TT)"

context
  fixes orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and negp :: "'e \<Rightarrow> 'e"
begin
notation negp ("~~ _" [70] 70)
notation orp (infixl "||" 60)


definition OrNeg2And :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> 'e expr" where
  "OrNeg2And x y =~~ ((~~ x) || (~~ y))"

end

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
begin
notation andp (infixl "&&" 65)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)


definition AndImp2Iff :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> 'e expr" where
  "AndImp2Iff x y =(x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x)"

end

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and falsep :: "'e"
begin
notation falsep ("FF")

notation impp (infixr "\<longrightarrow>\<^sub>p" 55)


definition FalseImp2True :: "'e expr" where
  "FalseImp2True =(FF) \<longrightarrow>\<^sub>p falsep"


definition FalseImp2Neg :: "'e expr \<Rightarrow> 'e expr" where
  "FalseImp2Neg x =x \<longrightarrow>\<^sub>p falsep"

end

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and negp :: "'e \<Rightarrow> 'e"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation negp ("~~ _" [70] 70)


definition ImpNeg2Or :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> 'e expr" where
  "ImpNeg2Or x y =(~~ x) \<longrightarrow>\<^sub>p y"

end

context MinimumLanguage
begin

definition ImpSelf2True :: "'e expr \<Rightarrow> 'e expr" where
  "ImpSelf2True x =x \<longrightarrow>\<^sub>p x"

end

context
  fixes negp :: "'e \<Rightarrow> 'e"
    and falsep :: "'e"
begin
notation negp ("~~ _" [70] 70)


definition NegFalse2True :: "'e expr" where
  "NegFalse2True =~~ falsep"

end

context
  fixes negp :: "'e \<Rightarrow> 'e"
    and truep :: "'e"
begin
notation negp ("~~ _" [70] 70)


definition NegTrue2False :: "'e expr" where
  "NegTrue2False =~~ truep"

end

context
  fixes orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and negp :: "'e \<Rightarrow> 'e"
begin

lemma OrNeg2And_Normal:
  "AndDefinition_Or_Neg (OrNeg2And orp negp) orp negp"
  by (unfold_locales, simp add: OrNeg2And_def)

end

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
begin

lemma AndImp2Iff_Normal:
  "IffDefinition_And_Imp (AndImp2Iff impp andp) andp impp"
  by (unfold_locales, simp add: AndImp2Iff_def)

end

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and falsep :: "'e"
begin

lemma FalseImp2True_Normal:
  "TrueDefinition_False_Imp (FalseImp2True impp falsep) falsep impp"
  by (unfold_locales, simp add: FalseImp2True_def)


lemma FalseImp2Neg_Normal:
  "NegDefinition_False_Imp (FalseImp2Neg impp falsep) falsep impp"
  by (unfold_locales, simp add: FalseImp2Neg_def)

end

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and negp :: "'e \<Rightarrow> 'e"
begin

lemma ImpNeg2Or_Normal:
  "OrDefinition_Imp_Neg (ImpNeg2Or impp negp) negp impp"
  by (unfold_locales, simp add: ImpNeg2Or_def)

end

context MinimumLanguage
begin

lemma ImpSelf2True_Normal:
  "TrueDefinition_Imp_Self (ImpSelf2True x) impp"
  by (unfold_locales, rule exI[of _ x], simp add: ImpSelf2True_def)

end

context
  fixes negp :: "'e \<Rightarrow> 'e"
    and falsep :: "'e"
begin

lemma NegFalse2True_Normal:
  "TrueDefinition_Neg_False (NegFalse2True negp falsep) falsep negp"
  by (unfold_locales, simp add: NegFalse2True_def)

end

context
  fixes negp :: "'e \<Rightarrow> 'e"
    and truep :: "'e"
begin

lemma NegTrue2False_Normal:
  "FalseDefinition_Neg_True (NegTrue2False negp truep) truep negp"
  by (unfold_locales, simp add: NegTrue2False_def)

end

lemma AndFromDefToAX_Or_Neg:
  fixes andp (infixl "&&" 65)
    and falsep ("FF")
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and negp ("~~ _" [70] 70)
    and orp (infixl "||" 60)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes AX: "MinimumAxiomatization impp provable"
    and OA: "OrAxiomatization impp orp provable"
    and FA: "FalseAxiomatization impp falsep provable"
    and NA: "IntuitionisticNegAxiomatization impp negp provable"
    and CP: "ClassicalAxiomatization impp provable"
    and DEF: "AndDefinition_Or_Neg andp orp negp"
  shows "AndAxiomatization impp andp provable"
proof -
  let ?D = "MinimumProvable_Operations.Provable2Derivable impp provable"
  have DP: "DerivableFromProvable impp provable ?D"
    by (rule MinimumProvable_Operations.Provable2Derivable_Normal)
  have PD: "ProvableFromDerivable provable ?D"
    by (rule Axiomatization2SequentCalculus_GammaPD[OF DP])
  have BSC: "BasicSequentCalculus ?D"
    by (rule Axiomatization2SequentCalculus_bSC[OF DP AX])
  have MSC: "MinimumSequentCalculus impp ?D"
    by (rule Axiomatization2SequentCalculus_minSC[OF DP AX])
  have OSC: "OrSequentCalculus orp ?D"
    by (rule Axiomatization2SequentCalculus_orpSC[OF PD BSC MSC OA])
  have NSC: "IntuitionisticNegSequentCalculus negp ?D"
    by (rule Axiomatization2SequentCalculus_inegpSC[OF PD BSC MSC NA])
  interpret PD: ProvableFromDerivable provable ?D by fact
  interpret BSC: BasicSequentCalculus ?D by fact
  interpret MSC: MinimumSequentCalculus impp ?D by fact
  interpret O: OrSequentCalculus orp ?D by fact
  interpret N: IntuitionisticNegSequentCalculus negp ?D by fact
  interpret DEF: AndDefinition_Or_Neg andp orp negp by fact
  show ?thesis
  proof
    fix x y
    let ?A = "(~~ x) || (~~ y)"
    let ?C = "insert y (insert x {})"
    have left: "?D (insert (~~ x) ?C) falsep"
    proof -
      have dx: "?D (insert (~~ x) ?C) x" by (rule BSC.derivable_assum) simp
      have dnx: "?D (insert (~~ x) ?C) (~~ x)"
        by (rule BSC.derivable_assum) simp
      show ?thesis by (rule N.derivables_contradiction_elim[OF dx dnx])
    qed
    have right: "?D (insert (~~ y) ?C) falsep"
    proof -
      have dy: "?D (insert (~~ y) ?C) y" by (rule BSC.derivable_assum) simp
      have dny: "?D (insert (~~ y) ?C) (~~ y)"
        by (rule BSC.derivable_assum) simp
      show ?thesis by (rule N.derivables_contradiction_elim[OF dy dny])
    qed
    have dfalse: "?D (insert ?A ?C) falsep"
      by (rule O.derivables_orp_elim[OF left right])
    have a_to_false: "?D ?C (?A \<longrightarrow>\<^sub>p FF)"
      by (rule MSC.derivables_impp_intros[OF dfalse])
    have bridge: "?D ?C ((?A \<longrightarrow>\<^sub>p FF) \<longrightarrow>\<^sub>p (~~ ?A))"
      by (rule derivables_weaken0[OF BSC PD provable_derives_negp[OF AX NA FA]])
    have dna: "?D ?C (~~ ?A)"
      by (rule MSC.derivables_modus_ponens[OF a_to_false bridge])
    have iy: "?D (insert x {}) (y \<longrightarrow>\<^sub>p (~~ ?A))"
      by (rule MSC.derivables_impp_intros[OF dna])
    have result: "?D {} (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (~~ ?A)))"
      by (rule MSC.derivables_impp_intros[OF iy])
    show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x && y)))"
      using result PD.provable_derivable[unfolded empty_context_def]
      by (simp only: DEF.orp_negp2andp)
  next
    fix x y
    let ?A = "(~~ x) || (~~ y)"
    let ?G = "{(~~ ?A)}"
    let ?H = "insert (~~ x) ?G"
    have dnx: "?D ?H (~~ x)" by (rule BSC.derivable_assum) simp
    have dA: "?D ?H ?A" by (rule O.derivables_orp_intros1[OF dnx])
    have dnA: "?D ?H (~~ ?A)" by (rule BSC.derivable_assum) simp
    have dfalse: "?D ?H falsep"
      by (rule N.derivables_contradiction_elim[OF dA dnA])
    have nx_to_false: "?D ?G ((~~ x) \<longrightarrow>\<^sub>p FF)"
      by (rule MSC.derivables_impp_intros[OF dfalse])
    have bridge: "?D ?G (((~~ x) \<longrightarrow>\<^sub>p FF) \<longrightarrow>\<^sub>p (~~ (~~ x)))"
      by (rule derivables_weaken0[OF BSC PD provable_derives_negp[OF AX NA FA]])
    have ddx: "?D ?G (~~ (~~ x))"
      by (rule MSC.derivables_modus_ponens[OF nx_to_false bridge])
    have dne: "?D ?G ((~~ (~~ x)) \<longrightarrow>\<^sub>p x)"
      by (rule derivables_weaken0[OF BSC PD provable_double_negp_elim[OF AX NA CP]])
    have dx: "?D ?G x" by (rule MSC.derivables_modus_ponens[OF ddx dne])
    have result: "?D {} ((~~ ?A) \<longrightarrow>\<^sub>p x)"
      by (rule MSC.derivables_impp_intros[OF dx])
    show "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p x)"
      using result PD.provable_derivable[unfolded empty_context_def]
      by (simp only: DEF.orp_negp2andp)
  next
    fix x y
    let ?A = "(~~ x) || (~~ y)"
    let ?G = "{(~~ ?A)}"
    let ?H = "insert (~~ y) ?G"
    have dny: "?D ?H (~~ y)" by (rule BSC.derivable_assum) simp
    have dA: "?D ?H ?A" by (rule O.derivables_orp_intros2[OF dny])
    have dnA: "?D ?H (~~ ?A)" by (rule BSC.derivable_assum) simp
    have dfalse: "?D ?H falsep"
      by (rule N.derivables_contradiction_elim[OF dA dnA])
    have ny_to_false: "?D ?G ((~~ y) \<longrightarrow>\<^sub>p FF)"
      by (rule MSC.derivables_impp_intros[OF dfalse])
    have bridge: "?D ?G (((~~ y) \<longrightarrow>\<^sub>p FF) \<longrightarrow>\<^sub>p (~~ (~~ y)))"
      by (rule derivables_weaken0[OF BSC PD provable_derives_negp[OF AX NA FA]])
    have ddy: "?D ?G (~~ (~~ y))"
      by (rule MSC.derivables_modus_ponens[OF ny_to_false bridge])
    have dne: "?D ?G ((~~ (~~ y)) \<longrightarrow>\<^sub>p y)"
      by (rule derivables_weaken0[OF BSC PD provable_double_negp_elim[OF AX NA CP]])
    have dy: "?D ?G y" by (rule MSC.derivables_modus_ponens[OF ddy dne])
    have result: "?D {} ((~~ ?A) \<longrightarrow>\<^sub>p y)"
      by (rule MSC.derivables_impp_intros[OF dy])
    show "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p y)"
      using result PD.provable_derivable[unfolded empty_context_def]
      by (simp only: DEF.orp_negp2andp)
  qed
qed

lemma IffFromDefToAX_And_Imp:
  fixes iffp (infix "<-->" 50)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes AND: "AndAxiomatization impp andp provable"
    and DEF: "IffDefinition_And_Imp iffp andp impp"
  shows "IffAxiomatization impp iffp provable"
proof -
  interpret AND: AndAxiomatization impp andp provable by fact
  interpret DEF: IffDefinition_And_Imp iffp andp impp by fact
  show ?thesis
  proof
    fix x y
    show "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y)))"
      by (simp only: DEF.andp_impp2iffp, rule AND.provable_andp_intros)
    show "\<turnstile>\<^sub>p ((x <--> y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      by (simp only: DEF.andp_impp2iffp, rule AND.provable_andp_elim1)
    show "\<turnstile>\<^sub>p ((x <--> y) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x))"
      by (simp only: DEF.andp_impp2iffp, rule AND.provable_andp_elim2)
  qed
qed

context
  fixes impp provable
  assumes AX: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation AX: MinimumAxiomatization impp provable by fact

lemma TrueFromDefToAX_False_Imp:
  assumes DEF: "TrueDefinition_False_Imp truep falsep impp"
  shows "TrueAxiomatization truep provable"
proof -
  interpret DEF: TrueDefinition_False_Imp truep falsep impp by fact
  show ?thesis
    by unfold_locales
      (simp only: DEF.falsep_impp2truep, rule MinimumAxiomatization.provable_impp_refl[OF AX])
qed

lemma NegFromDefToAX_False_Imp:
  fixes negp ("~~ _" [70] 70)
  assumes FALSE: "FalseAxiomatization impp falsep provable"
    and DEF: "NegDefinition_False_Imp negp falsep impp"
  shows "IntuitionisticNegAxiomatization impp negp provable"
proof -
  interpret FALSE: FalseAxiomatization impp falsep provable by fact
  interpret DEF: NegDefinition_False_Imp negp falsep impp by fact
  show ?thesis
  proof
    fix x y
    show "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (~~ y)))"
      by (simp only: DEF.falsep_impp2negp, rule MinimumAxiomatization.provable_impp_trans[OF AX])
  next
    fix x y
    have "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p falsep) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX FALSE.provable_falsep_elim])
    then show "\<turnstile>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      by (simp only: DEF.falsep_impp2negp)
  next
    fix x
    show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (~~ (~~ x)))"
      by (simp only: DEF.falsep_impp2negp, rule MinimumAxiomatization.aux_minimun_theorem02[OF AX])
  qed
qed

lemma OrFromDefToAX_Imp_Neg:
  fixes negp ("~~ _" [70] 70)
    and orp (infixl "||" 60)
  assumes NA: "IntuitionisticNegAxiomatization impp negp provable"
    and CP: "ClassicalAxiomatization impp provable"
    and DEF: "OrDefinition_Imp_Neg orp negp impp"
  shows "OrAxiomatization impp orp provable"
proof -
  interpret DEF: OrDefinition_Imp_Neg orp negp impp by fact
  have CA: "ClassicAnalysis impp negp provable"
    by standard (rule provable_classic_analysis[OF AX NA CP])
  let ?D = "MinimumProvable_Operations.Provable2Derivable impp provable"
  have DP: "DerivableFromProvable impp provable ?D"
    by (rule MinimumProvable_Operations.Provable2Derivable_Normal)
  have PD: "ProvableFromDerivable provable ?D"
    by (rule Axiomatization2SequentCalculus_GammaPD[OF DP])
  have BSC: "BasicSequentCalculus ?D"
    by (rule Axiomatization2SequentCalculus_bSC[OF DP AX])
  have MSC: "MinimumSequentCalculus impp ?D"
    by (rule Axiomatization2SequentCalculus_minSC[OF DP AX])
  interpret PD: ProvableFromDerivable provable ?D by fact
  interpret BSC: BasicSequentCalculus ?D by fact
  interpret MSC: MinimumSequentCalculus impp ?D by fact
  interpret CA: ClassicAnalysis impp negp provable by fact
  show ?thesis
  proof
    fix x y
    show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x || y))"
      by (simp only: DEF.impp_negp2orp,
          rule provable_contradiction_elim2[OF AX NA])
  next
    fix x y
    show "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p (x || y))"
      by (simp only: DEF.impp_negp2orp,
          rule MinimumAxiomatization.provable_axiom1[OF AX])
  next
    fix x y z
    let ?A = "x \<longrightarrow>\<^sub>p z"
    let ?Bf = "y \<longrightarrow>\<^sub>p z"
    let ?C = "(~~ x) \<longrightarrow>\<^sub>p y"
    let ?G = "insert ?C (insert ?Bf (insert ?A {}))"
    have dA: "?D ?G ?A" by (rule BSC.derivable_assum) simp
    have dBf: "?D ?G ?Bf" by (rule BSC.derivable_assum) simp
    have dC: "?D ?G ?C" by (rule BSC.derivable_assum) simp
    have nxz: "?D ?G ((~~ x) \<longrightarrow>\<^sub>p z)"
      by (rule derivables_impp_trans[OF BSC MSC dC dBf])
    have classic: "?D ?G (?A \<longrightarrow>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p z))"
      by (rule derivables_weaken0[OF BSC PD CA.classic_analysis])
    have step: "?D ?G (((~~ x) \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p z)"
      by (rule MSC.derivables_modus_ponens[OF dA classic])
    have dz: "?D ?G z" by (rule MSC.derivables_modus_ponens[OF nxz step])
    have iC: "?D (insert ?Bf (insert ?A {})) (?C \<longrightarrow>\<^sub>p z)"
      by (rule MSC.derivables_impp_intros[OF dz])
    have iB: "?D (insert ?A {}) (?Bf \<longrightarrow>\<^sub>p (?C \<longrightarrow>\<^sub>p z))"
      by (rule MSC.derivables_impp_intros[OF iC])
    have result: "?D {} (?A \<longrightarrow>\<^sub>p (?Bf \<longrightarrow>\<^sub>p (?C \<longrightarrow>\<^sub>p z)))"
      by (rule MSC.derivables_impp_intros[OF iB])
    show "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p z)))"
      using result PD.provable_derivable[unfolded empty_context_def]
      by (simp only: DEF.impp_negp2orp)
  qed
qed

lemma TrueFromDefToAX_Imp_Self:
  fixes truep ("TT")
  assumes DEF: "TrueDefinition_Imp_Self truep impp"
  shows "TrueAxiomatization truep provable"
proof -
  interpret DEF: TrueDefinition_Imp_Self truep impp by fact
  obtain x where "TT = (x \<longrightarrow>\<^sub>p x)" using DEF.impp_self2truep by blast
  then show ?thesis
    by unfold_locales (simp add: MinimumAxiomatization.provable_impp_refl[OF AX])
qed

lemma TrueFromDefToAX_Neg_False:
  fixes falsep ("FF")
    and negp ("~~ _" [70] 70)
  assumes FALSE: "FalseAxiomatization impp falsep provable"
    and NA: "IntuitionisticNegAxiomatization impp negp provable"
    and DEF: "TrueDefinition_Neg_False truep falsep negp"
  shows "TrueAxiomatization truep provable"
proof -
  interpret DEF: TrueDefinition_Neg_False truep falsep negp by fact
  have bridge: "\<turnstile>\<^sub>p ((FF \<longrightarrow>\<^sub>p falsep) \<longrightarrow>\<^sub>p (~~ FF))"
    by (rule provable_derives_negp[OF AX NA FALSE])
  have nf: "\<turnstile>\<^sub>p (~~ FF)"
    by (rule AX.provables_modus_ponens[OF bridge MinimumAxiomatization.provable_impp_refl[OF AX]])
  show ?thesis by unfold_locales (simp only: DEF.negp_falsep2truep, rule nf)
qed

lemma FalseFromDefToAX_Neg_True:
  fixes falsep ("FF")
    and negp ("~~ _" [70] 70)
    and truep ("TT")
  assumes TRUE: "TrueAxiomatization truep provable"
    and NA: "IntuitionisticNegAxiomatization impp negp provable"
    and DEF: "FalseDefinition_Neg_True falsep truep negp"
  shows "FalseAxiomatization impp falsep provable"
proof -
  interpret TRUE: TrueAxiomatization truep provable by fact
  interpret DEF: FalseDefinition_Neg_True falsep truep negp by fact
  show ?thesis
  proof
    fix x
    have step: "\<turnstile>\<^sub>p ((~~ TT) \<longrightarrow>\<^sub>p x)"
      by (rule AX.provables_modus_ponens[OF
            provable_contradiction_elim2[OF AX NA] TRUE.provable_truep_intros])
    then show "\<turnstile>\<^sub>p (FF \<longrightarrow>\<^sub>p x)"
      by (simp only: DEF.negp_truep2falsep)
  qed
qed

end

ML \<open>
local
  fun first_rule ths ctxt =
    SIMPLE_METHOD' (FIRST' (map (fn th => resolve_tac ctxt [th]) ths))
in
  val setup_connective_methods =
    Method.setup @{binding AddConnective_iffp}
      (Scan.succeed (first_rule [@{thm IffFromDefToAX_And_Imp}]))
      "construct the derived iff connective from conjunction and implication" #>
    Method.setup @{binding AddConnective_truep}
      (Scan.succeed (first_rule [@{thm TrueFromDefToAX_False_Imp}]))
      "construct the derived true connective from false and implication" #>
    Method.setup @{binding AddConnective_negp}
      (Scan.succeed (first_rule [@{thm NegFromDefToAX_False_Imp}]))
      "construct the derived negation connective from false and implication" #>
    Method.setup @{binding AddConnective_truep_impp_self}
      (Scan.succeed (first_rule [@{thm TrueFromDefToAX_Imp_Self}]))
      "construct the derived true connective from a self implication"
end
\<close>

setup \<open>setup_connective_methods\<close>

end
