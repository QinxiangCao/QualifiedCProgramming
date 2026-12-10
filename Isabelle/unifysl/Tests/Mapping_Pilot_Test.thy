theory Mapping_Pilot_Test
  imports Unifysl.Facade Unifysl.Sound_Classical_Trivial
begin

context MinimumAxiomatization
begin

lemma local_reflexivity_api: "provable (impp x x)"
  by (rule provable_impp_refl)

lemma local_multi_imp_api:
  "provable (impp x y) \<Longrightarrow> provable (impp (multi_imp xs x) (multi_imp xs y))"
  by (rule provable_multi_imp_weaken)

end

context Derivable
begin

lemma local_sequent_property_api:
  "DeductionSubst \<Longrightarrow> DeductionSubst1"
  by (rule DeductionSubst_2_DeductionSubst1)

end

context TrivialMinimumSemantics
begin

lemma local_soundness_api:
  "satisfies m (impp x y) \<Longrightarrow> satisfies m x \<Longrightarrow> satisfies m y"
  by (rule sound_modus_ponens)

end

interpretation Pilot_Imp: MinimumAxiomatization
  "\<lambda>x y::bool. x \<longrightarrow> y" "\<lambda>x. x"
  by unfold_locales auto

interpretation Pilot_And: MinimumAxiomatization
  "\<lambda>x y::bool. x \<and> y" "\<lambda>_. True"
  by unfold_locales auto

lemma same_carrier_independent_operations:
  "Pilot_Imp.multi_imp [False] False \<noteq> Pilot_And.multi_imp [False] False"
  by (simp add: MinimumLanguage.multi_imp_def)

lemma interpreted_derived_rule:
  "((x::bool) \<longrightarrow> x)"
  by (rule Pilot_Imp.provable_impp_refl)

end
