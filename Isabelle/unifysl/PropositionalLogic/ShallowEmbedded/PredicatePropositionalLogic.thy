theory PredicatePropositionalLogic
  imports
    "../../GeneralLogic/ShallowEmbedded/PredicateAsLang"
    "../../MinimumLogic/ProofTheory/Minimum"
    "../../MinimumLogic/Semantics/SemanticEquiv"
    "../ProofTheory/Classical"
    "../Sound/PropositionalSound_Classical_Trivial"
    "../Semantics/PropositionalKripke"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/ShallowEmbedded/PredicatePropositionalLogic.v
  Rocq SHA-256: CF283BE6A9EE6786F8AD6B5467E3C4BCEEB1B5E069CFAF4A43AC85D428362F6A
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/ShallowEmbedded/PredicatePropositionalLogic.lean
  Lean SHA-256: 7B0CA3723EE80CE7EEF4A39E432725198013D41F3822ED8F12A47E2085BF43CC

  Rocq instances are explicit Isabelle definitions and proved interpretation
  theorems.  No global type-class instance is installed, so the same HOL
  carrier can still host more than one logic interpretation.
\<close>

definition Pred_minL :: "'a Pred_L \<Rightarrow> 'a Pred_L \<Rightarrow> 'a Pred_L" where
  "Pred_minL = Trivial.Semantics.impp"

definition Pred_andpL :: "'a Pred_L \<Rightarrow> 'a Pred_L \<Rightarrow> 'a Pred_L" where
  "Pred_andpL = PropositionalTrivial.Semantics.andp"

definition Pred_orpL :: "'a Pred_L \<Rightarrow> 'a Pred_L \<Rightarrow> 'a Pred_L" where
  "Pred_orpL = PropositionalTrivial.Semantics.orp"

definition Pred_falsepL :: "'a Pred_L" where
  "Pred_falsepL = PropositionalTrivial.Semantics.falsep"

lemma Pred_tminSM: "TrivialMinimumSemantics (Pred_minL ::
    'a Pred_L \<Rightarrow> 'a Pred_L \<Rightarrow> 'a Pred_L) Pred_SM"
  unfolding Pred_minL_def Pred_SM_def
  by (unfold_locales, simp add: Trivial.Semantics.impp_def)


interpretation Pred_tminSM: TrivialMinimumSemantics "(Pred_minL ::
    'a Pred_L \<Rightarrow> 'a Pred_L \<Rightarrow> 'a Pred_L)" "Pred_SM"
  by (rule Pred_tminSM)



lemma Pred_andpSM: "AndSemantics Pred_SM (Pred_andpL ::
    'a Pred_L \<Rightarrow> 'a Pred_L \<Rightarrow> 'a Pred_L)"
  unfolding Pred_andpL_def Pred_SM_def
  by (unfold_locales, simp add: PropositionalTrivial.Semantics.andp_def)


interpretation Pred_andpSM: AndSemantics "Pred_SM" "(Pred_andpL ::
    'a Pred_L \<Rightarrow> 'a Pred_L \<Rightarrow> 'a Pred_L)"
  by (rule Pred_andpSM)



lemma Pred_orpSM: "OrSemantics Pred_SM (Pred_orpL ::
    'a Pred_L \<Rightarrow> 'a Pred_L \<Rightarrow> 'a Pred_L)"
  unfolding Pred_orpL_def Pred_SM_def
  by (unfold_locales, simp add: PropositionalTrivial.Semantics.orp_def)


interpretation Pred_orpSM: OrSemantics "Pred_SM" "(Pred_orpL ::
    'a Pred_L \<Rightarrow> 'a Pred_L \<Rightarrow> 'a Pred_L)"
  by (rule Pred_orpSM)



lemma Pred_falsepSM:
  "FalseSemantics Pred_SM (Pred_falsepL :: 'a Pred_L)"
  unfolding Pred_falsepL_def Pred_SM_def
  by (unfold_locales, simp add: PropositionalTrivial.Semantics.falsep_def)


interpretation Pred_falsepSM: FalseSemantics "Pred_SM" "(Pred_falsepL :: 'a Pred_L)"
  by (rule Pred_falsepSM)



definition Pred_Gamma :: "'a Pred_L \<Rightarrow> bool" where
  "Pred_Gamma x \<longleftrightarrow> (\<forall>a. a \<in> x)"

interpretation Pred_minAX: MinimumAxiomatization
  "Pred_minL :: 'a Pred_L \<Rightarrow> 'a Pred_L \<Rightarrow> 'a Pred_L" Pred_Gamma
proof
  show "\<And>x y. Pred_Gamma (Pred_minL x y) \<Longrightarrow> Pred_Gamma x \<Longrightarrow>
      Pred_Gamma y"
    unfolding Pred_Gamma_def Pred_minL_def Trivial.Semantics.impp_def by blast
  show "\<And>x y. Pred_Gamma (Pred_minL x (Pred_minL y x))"
    unfolding Pred_Gamma_def Pred_minL_def Trivial.Semantics.impp_def by blast
  show "\<And>x y z. Pred_Gamma
      (Pred_minL (Pred_minL x (Pred_minL y z))
        (Pred_minL (Pred_minL x y) (Pred_minL x z)))"
    unfolding Pred_Gamma_def Pred_minL_def Trivial.Semantics.impp_def by blast
qed

interpretation Pred_andpAX: AndAxiomatization Pred_minL
  "Pred_andpL :: 'a Pred_L \<Rightarrow> 'a Pred_L \<Rightarrow> 'a Pred_L" Pred_Gamma
proof
  show "\<And>x y. Pred_Gamma (Pred_minL x (Pred_minL y (Pred_andpL x y)))"
    unfolding Pred_Gamma_def Pred_minL_def Pred_andpL_def
      Trivial.Semantics.impp_def PropositionalTrivial.Semantics.andp_def by blast
  show "\<And>x y. Pred_Gamma (Pred_minL (Pred_andpL x y) x)"
    unfolding Pred_Gamma_def Pred_minL_def Pred_andpL_def
      Trivial.Semantics.impp_def PropositionalTrivial.Semantics.andp_def by blast
  show "\<And>x y. Pred_Gamma (Pred_minL (Pred_andpL x y) y)"
    unfolding Pred_Gamma_def Pred_minL_def Pred_andpL_def
      Trivial.Semantics.impp_def PropositionalTrivial.Semantics.andp_def by blast
qed

interpretation Pred_orpAX: OrAxiomatization Pred_minL
  "Pred_orpL :: 'a Pred_L \<Rightarrow> 'a Pred_L \<Rightarrow> 'a Pred_L" Pred_Gamma
proof
  show "\<And>x y. Pred_Gamma (Pred_minL x (Pred_orpL x y))"
    unfolding Pred_Gamma_def Pred_minL_def Pred_orpL_def
      Trivial.Semantics.impp_def PropositionalTrivial.Semantics.orp_def by blast
  show "\<And>x y. Pred_Gamma (Pred_minL y (Pred_orpL x y))"
    unfolding Pred_Gamma_def Pred_minL_def Pred_orpL_def
      Trivial.Semantics.impp_def PropositionalTrivial.Semantics.orp_def by blast
  show "\<And>x y z. Pred_Gamma
      (Pred_minL (Pred_minL x z)
        (Pred_minL (Pred_minL y z) (Pred_minL (Pred_orpL x y) z)))"
    unfolding Pred_Gamma_def Pred_minL_def Pred_orpL_def
      Trivial.Semantics.impp_def PropositionalTrivial.Semantics.orp_def by blast
qed

interpretation Pred_falsepAX: FalseAxiomatization Pred_minL
  "Pred_falsepL :: 'a Pred_L" Pred_Gamma
proof
  show "\<And>x. Pred_Gamma (Pred_minL Pred_falsepL x)"
    unfolding Pred_Gamma_def Pred_minL_def Pred_falsepL_def
      Trivial.Semantics.impp_def PropositionalTrivial.Semantics.falsep_def by blast
qed

lemma Pred_kiSM:
  "KripkeIntuitionisticSemantics unit_Kworlds unit_kMD
    (Pred_SM :: 'a Pred_L \<Rightarrow> 'a \<Rightarrow> bool) (=) ()"
  by (rule eqR_KripkeIntuitionistic)


interpretation Pred_kiSM: KripkeIntuitionisticSemantics "unit_Kworlds" "unit_kMD" "(Pred_SM :: 'a Pred_L \<Rightarrow> 'a \<Rightarrow> bool)" "(=)" "()"
  by (rule Pred_kiSM)



lemma Pred_kminSM:
  "KripkeMinimumSemantics Pred_minL unit_Kworlds unit_kMD
    (Pred_SM :: 'a Pred_L \<Rightarrow> 'a \<Rightarrow> bool) (=) ()"
  by (rule Trivial2Kripke[OF Pred_tminSM])


interpretation Pred_kminSM: KripkeMinimumSemantics "Pred_minL" "unit_Kworlds" "unit_kMD" "(Pred_SM :: 'a Pred_L \<Rightarrow> 'a \<Rightarrow> bool)" "(=)" "()"
  by (rule Pred_kminSM)



lemma Pred_kandpSM:
  "KripkeAndSemantics Pred_andpL unit_Kworlds unit_kMD ()
    (Pred_SM :: 'a Pred_L \<Rightarrow> 'a \<Rightarrow> bool)"
proof
  fix x y
  show "KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () (Pred_andpL x y) =
    kripke_andp_on (unit_Kworlds ())
      (KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () x)
      (KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () y)"
    unfolding KripkeSemantics.Kdenotation_def unit_Kworlds_def unit_kMD_def Pred_SM_def
      Pred_andpL_def PropositionalTrivial.Semantics.andp_def kripke_andp_on_def kripke_andp_def by auto
qed


interpretation Pred_kandpSM: KripkeAndSemantics "Pred_andpL" "unit_Kworlds" "unit_kMD" "()" "(Pred_SM :: 'a Pred_L \<Rightarrow> 'a \<Rightarrow> bool)"
  by (rule Pred_kandpSM)





lemma Pred_korpSM:
  "KripkeOrSemantics Pred_orpL unit_Kworlds unit_kMD ()
    (Pred_SM :: 'a Pred_L \<Rightarrow> 'a \<Rightarrow> bool)"
proof
  fix x y
  show "KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () (Pred_orpL x y) =
    kripke_orp_on (unit_Kworlds ())
      (KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () x)
      (KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () y)"
    unfolding KripkeSemantics.Kdenotation_def unit_Kworlds_def unit_kMD_def Pred_SM_def
      Pred_orpL_def PropositionalTrivial.Semantics.orp_def kripke_orp_on_def kripke_orp_def by auto
qed


interpretation Pred_korpSM: KripkeOrSemantics "Pred_orpL" "unit_Kworlds" "unit_kMD" "()" "(Pred_SM :: 'a Pred_L \<Rightarrow> 'a \<Rightarrow> bool)"
  by (rule Pred_korpSM)





lemma Pred_kfalsepSM:
  "KripkeFalseSemantics (Pred_falsepL :: 'a Pred_L) unit_Kworlds unit_kMD () Pred_SM"
proof
  show "KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () Pred_falsepL =
    kripke_falsep_on (unit_Kworlds ())"
    unfolding KripkeSemantics.Kdenotation_def unit_Kworlds_def unit_kMD_def Pred_SM_def
      Pred_falsepL_def PropositionalTrivial.Semantics.falsep_def kripke_falsep_on_def kripke_falsep_def
    by auto
qed


interpretation Pred_kfalsepSM: KripkeFalseSemantics "(Pred_falsepL :: 'a Pred_L)" "unit_Kworlds" "unit_kMD" "()" "Pred_SM"
  by (rule Pred_kfalsepSM)





end








