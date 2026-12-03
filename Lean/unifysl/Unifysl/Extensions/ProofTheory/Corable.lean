import Unifysl.Extensions.ProofTheory.Stable
import Unifysl.SeparationLogic.ProofTheory.Corable

namespace Unifysl.Extensions.ProofTheory.Corable

open Unifysl PropositionalLanguageNotation SeparationLogicNotation Relation_ext

variable {L : Language.{u}}

instance CorableAxiomatization2StableProperIff
    [MinimumLanguage L] [AndLanguage L] [IffLanguage L] [SepconLanguage L] [Γ : Provable L]
    [MinimumAxiomatization L Γ] [IffAxiomatization L Γ] [C : Corable L]
    [Corable_withAxiomatization L Γ C] : StableProperIff L Γ (@corable _ C) where
  stable_proper_iffp := ⟨fun x y h => ⟨corable_preserved' x y h,
    corable_preserved' y x (solve_iffp_intros_minimal _ _
      (MinimumAxiomatization.modus_ponens _ _ (IffAxiomatization.provable_iffp_elim2 x y) h)
      (MinimumAxiomatization.modus_ponens _ _ (IffAxiomatization.provable_iffp_elim1 x y) h))⟩⟩

instance CorableAxiomatization2SeparationAbsorbStable
    [MinimumLanguage L] [AndLanguage L] [IffLanguage L] [SepconLanguage L] [Γ : Provable L]
    [C : Corable L] [Corable_withAxiomatization L Γ C] : SeparationAbsorbStable L Γ (@corable _ C) :=
  ⟨corable_andp_sepcon1 (GammaP := Γ)⟩

theorem corable_impp [MinimumLanguage L] [C : Corable L] [ImpStable L (@corable _ C)] :
    ∀ x y : @Language.expr L, corable x → corable y → corable (x ⟶ y) := impp_stable
theorem corable_andp [AndLanguage L] [C : Corable L] [AndStable L (@corable _ C)] :
    ∀ x y : @Language.expr L, corable x → corable y → corable (x && y) := andp_stable
theorem corable_orp [OrLanguage L] [C : Corable L] [OrStable L (@corable _ C)] :
    ∀ x y : @Language.expr L, corable x → corable y → corable (x || y) := orp_stable
theorem corable_iffp [MinimumLanguage L] [AndLanguage L] [IffLanguage L]
    [C : Corable L] [ImpStable L (@corable _ C)] [AndStable L (@corable _ C)] [IffDefinition_And_Imp L] :
    ∀ x y : @Language.expr L, corable x → corable y → corable (x ⟷ y) := iffp_stable
theorem corable_falsep [FalseLanguage L] [C : Corable L] [FalseStable L (@corable _ C)] :
    corable (FF : @Language.expr L) := falsep_stable
theorem corable_truep [MinimumLanguage L] [FalseLanguage L] [TrueLanguage L]
    [C : Corable L] [ImpStable L (@corable _ C)] [FalseStable L (@corable _ C)] [TrueDefinition_False_Imp L] :
    corable (TT : @Language.expr L) := truep_stable
theorem corable_sepcon [SepconLanguage L] [WandLanguage L] [C : Corable L] [SeparationStable L (@corable _ C)] :
    ∀ x y : @Language.expr L, corable x → corable y → corable (x * y) := sepcon_stable
theorem corable_wand [SepconLanguage L] [WandLanguage L] [C : Corable L] [SeparationStable L (@corable _ C)] :
    ∀ x y : @Language.expr L, corable x → corable y → corable (x -* y) := wand_stable

instance corable_proper_iff [MinimumLanguage L] [AndLanguage L] [IffLanguage L] [SepconLanguage L]
    [Γ : Provable L] [MinimumAxiomatization L Γ] [IffAxiomatization L Γ] [C : Corable L]
    [Corable_withAxiomatization L Γ C] : Proper ((fun x y => @provable L Γ (x ⟷ y)) ==> Iff) (@corable _ C) :=
  (CorableAxiomatization2StableProperIff (Γ := Γ) (C := C)).stable_proper_iffp


theorem corable_andp_sepcon2 [MinimumLanguage L] [AndLanguage L] [IffLanguage L] [SepconLanguage L]
    [Γ : Provable L] [MinimumAxiomatization L Γ] [AndAxiomatization L Γ] [IffAxiomatization L Γ]
    [SepconAxiomatization L Γ] [C : Corable L] [Corable_withAxiomatization L Γ C]
    (x y z : @Language.expr L) (hy : corable y) :
    provable (((x && y) * z) ⟷ (y && (x * z))) := Unifysl.corable_andp_sepcon2 y x z hy

theorem corable_sepcon_andp1 [MinimumLanguage L] [AndLanguage L] [IffLanguage L] [SepconLanguage L]
    [Γ : Provable L] [MinimumAxiomatization L Γ] [AndAxiomatization L Γ] [IffAxiomatization L Γ]
    [SepconAxiomatization L Γ] [C : Corable L] [Corable_withAxiomatization L Γ C]
    (x y z : @Language.expr L) (hy : corable y) :
    provable ((x * (y && z)) ⟷ (y && (x * z))) := Unifysl.corable_sepcon_andp1 y x z hy

theorem corable_sepcon_andp2 [MinimumLanguage L] [AndLanguage L] [IffLanguage L] [SepconLanguage L]
    [Γ : Provable L] [MinimumAxiomatization L Γ] [AndAxiomatization L Γ] [IffAxiomatization L Γ]
    [SepconAxiomatization L Γ] [C : Corable L] [Corable_withAxiomatization L Γ C]
    (x y z : @Language.expr L) (hz : corable z) :
    provable ((x * (y && z)) ⟷ (z && (x * y))) := Unifysl.corable_sepcon_andp2 z x y hz


private theorem fold_and [MinimumLanguage L] [AndLanguage L] [Γ : Provable L]
    [MinimumAxiomatization L Γ] [AndAxiomatization L Γ] {x y z : @Language.expr L} (hxy : provable (x ⟶ y)) (hxz : provable (x ⟶ z)) :
    provable (x ⟶ (y && z)) := by
  apply MinimumAxiomatization.modus_ponens _ _ _ hxz
  apply MinimumAxiomatization.modus_ponens _ _ (MinimumAxiomatization.axiom2 x z (y && z))
  exact solve_impp_trans x y _ hxy (AndAxiomatization.provable_andp_intros y z)

private theorem derives_left [MinimumLanguage L] [AndLanguage L] [IffLanguage L] [TrueLanguage L] [SepconLanguage L]
    [Γ : Provable L] [MinimumAxiomatization L Γ] [AndAxiomatization L Γ] [IffAxiomatization L Γ]
    [TrueAxiomatization L Γ] [SepconAxiomatization L Γ] [C : Corable L] [Corable_withAxiomatization L Γ C]
    (x y : @Language.expr L) (hx : corable x) :
    provable ((x * y) ⟶ x) := by
  apply solve_impp_trans _ ((x && TT) * y) _
  · exact SepconAxiomatization.sepcon_mono _ _ _ _ (provable_derives_andp_truep x) (provable_impp_refl y)
  apply solve_impp_trans _ (x && (TT * y)) _
  · exact MinimumAxiomatization.modus_ponens _ _ (IffAxiomatization.provable_iffp_elim1 _ _) (corable_andp_sepcon1 x TT y hx)
  · exact AndAxiomatization.provable_andp_elim1 _ _

theorem corable_sepcon_imply_andp [MinimumLanguage L] [AndLanguage L] [IffLanguage L] [TrueLanguage L] [SepconLanguage L]
    [Γ : Provable L] [MinimumAxiomatization L Γ] [AndAxiomatization L Γ] [IffAxiomatization L Γ]
    [TrueAxiomatization L Γ] [SepconAxiomatization L Γ] [C : Corable L] [Corable_withAxiomatization L Γ C]
    (x y : @Language.expr L) (hx : corable x) (hy : corable y) :
    provable ((x * y) ⟶ (x && y)) := by
  exact fold_and (derives_left x y hx)
    (solve_impp_trans _ (y * x) _ (SepconAxiomatization.sepcon_comm_impp x y) (derives_left y x hy))

theorem corable_sepcon_is_andp [MinimumLanguage L] [AndLanguage L] [IffLanguage L] [TrueLanguage L] [SepconLanguage L]
    [Γ : Provable L] [MinimumAxiomatization L Γ] [AndAxiomatization L Γ] [IffAxiomatization L Γ]
    [TrueAxiomatization L Γ] [SepconAxiomatization L Γ] [C : Corable L] [Corable_withAxiomatization L Γ C]
    [ExtSeparationLogic L Γ]
    (x y : @Language.expr L) (hx : corable x) (hy : corable y) :
    provable ((x * y) ⟷ (x && y)) := by
  apply solve_iffp_intros_minimal _ _ (corable_sepcon_imply_andp x y hx hy)
  apply solve_impp_trans _ (x * (y && TT)) _
  · apply solve_impp_trans _ (y && (x * TT)) _
    · exact fold_and (AndAxiomatization.provable_andp_elim2 x y)
        (solve_impp_trans _ x _ (AndAxiomatization.provable_andp_elim1 x y) (ExtSeparationLogic.sepcon_ext x))
    · exact MinimumAxiomatization.modus_ponens _ _ (IffAxiomatization.provable_iffp_elim2 _ _) (corable_sepcon_andp1 x y TT hy)
  · exact SepconAxiomatization.sepcon_mono _ _ _ _ (provable_impp_refl x) (AndAxiomatization.provable_andp_elim1 y TT)

end Unifysl.Extensions.ProofTheory.Corable
