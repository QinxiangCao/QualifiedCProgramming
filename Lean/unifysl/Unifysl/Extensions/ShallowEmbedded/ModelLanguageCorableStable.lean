import Unifysl.Extensions.ProofTheory.Stable
import Unifysl.SeparationLogic.ShallowEmbedded.ModelLanguageSeparationLogic

namespace Unifysl.Extensions.ShallowEmbedded.ModelLanguageCorableStable

open Unifysl.SeparationLogic.ShallowEmbedded.ModelLanguageSeparationLogic
open Unifysl.MinimumLogic.ShallowEmbedded.ModelLanguageMinimumLogic
  (ImppDefinition_Model Model2Impp_Normal)
open Unifysl.PropositionalLogic.ShallowEmbedded.ModelLanguagePropositionalLogic
  (Model2Andp Model2Andp_Normal AndpDefinition_Model
   Model2Orp Model2Orp_Normal OrpDefinition_Model
   Model2Falsep Model2Falsep_Normal FalsepDefinition_Model)

variable {M : Model.{u}} [Join (@Model.model M)]

theorem CorableDefinition_Join2ImpStable
    [op : MinimumLanguage (Model_L M)] [ImppDefinition_Model op]
    [Cor : Corable (Model_L M)] [CorableDefinition_Join Cor] :
    ImpStable (Model_L M) (@corable _ Cor) := by
  constructor
  intro x y hx hy
  rw [CorableDefinition_Join.join2corable] at hx hy ⊢
  rw [ImppDefinition_Model.model2impp]
  intro m₁ m₂ m hj
  exact imp_congr (hx m₁ m₂ m hj) (hy m₁ m₂ m hj)

theorem Join2Corable_ImpStable :
    @ImpStable (Model_L M) (Model2Impp M) (@corable _ (Join2Corable M)) := by
  letI := Join2Corable_Normal M
  letI := Model2Impp_Normal M
  exact CorableDefinition_Join2ImpStable (op := Model2Impp M) (Cor := Join2Corable M)

theorem CorableDefinition_Join2AndStable
    [op : AndLanguage (Model_L M)] [AndpDefinition_Model op]
    [Cor : Corable (Model_L M)] [CorableDefinition_Join Cor] :
    AndStable (Model_L M) (@corable _ Cor) := by
  constructor
  intro x y hx hy
  rw [CorableDefinition_Join.join2corable] at hx hy ⊢
  rw [AndpDefinition_Model.model2andp]
  intro m₁ m₂ m hj
  exact and_congr (hx m₁ m₂ m hj) (hy m₁ m₂ m hj)

theorem Join2Corable_AndStable :
    @AndStable (Model_L M) (Model2Andp M) (@corable _ (Join2Corable M)) := by
  letI := Join2Corable_Normal M
  letI := Model2Andp_Normal M
  exact CorableDefinition_Join2AndStable (op := Model2Andp M) (Cor := Join2Corable M)

theorem CorableDefinition_Join2OrStable
    [op : OrLanguage (Model_L M)] [OrpDefinition_Model op]
    [Cor : Corable (Model_L M)] [CorableDefinition_Join Cor] :
    OrStable (Model_L M) (@corable _ Cor) := by
  constructor
  intro x y hx hy
  rw [CorableDefinition_Join.join2corable] at hx hy ⊢
  rw [OrpDefinition_Model.model2orp]
  intro m₁ m₂ m hj
  exact or_congr (hx m₁ m₂ m hj) (hy m₁ m₂ m hj)

theorem Join2Corable_OrStable :
    @OrStable (Model_L M) (Model2Orp M) (@corable _ (Join2Corable M)) := by
  letI := Join2Corable_Normal M
  letI := Model2Orp_Normal M
  exact CorableDefinition_Join2OrStable (op := Model2Orp M) (Cor := Join2Corable M)

theorem CorableDefinition_Join2FalseStable
    [op : FalseLanguage (Model_L M)] [FalsepDefinition_Model op]
    [Cor : Corable (Model_L M)] [CorableDefinition_Join Cor] :
    FalseStable (Model_L M) (@corable _ Cor) := by
  constructor
  rw [CorableDefinition_Join.join2corable, FalsepDefinition_Model.model2falsep]
  exact fun _ _ _ _ => Iff.rfl

theorem Join2Corable_FalseStable :
    @FalseStable (Model_L M) (Model2Falsep M) (@corable _ (Join2Corable M)) := by
  letI := Join2Corable_Normal M
  letI := Model2Falsep_Normal M
  exact CorableDefinition_Join2FalseStable (op := Model2Falsep M) (Cor := Join2Corable M)

variable [SeparationAlgebra (@Model.model M)] [Unit (@Model.model M)] [UnitJoinRelation (@Model.model M)]

theorem CorableDefinition_Join2SeparationStable [Cor : Corable (Model_L M)] [CorableDefinition_Join Cor] :
    @SeparationStable (Model_L M) (Join2Sepcon M) (Join2Wand M) (@corable _ Cor) := by
  letI := Join2Sepcon M
  letI := Join2Wand M
  refine ⟨?_, ?_⟩ <;> intro x y hx hy <;> rw [CorableDefinition_Join.join2corable] at hx hy ⊢
  · intro a b c hab
    constructor
    · rintro ⟨u, v, huv, hu, hv⟩
      obtain ⟨vb, hvb, huvb⟩ := join_assoc _ _ _ _ _ huv hab
      exact ⟨u, vb, huvb, hu, (hy _ _ _ hvb).mp hv⟩
    · rintro ⟨u, v, huv, hu, hv⟩
      obtain ⟨e, _, hae⟩ := unit_join a
      exact ⟨a, e, hae, (hx _ _ _ hab).mpr ((hx _ _ _ huv).mp hu),
        (hy _ _ _ (join_comm _ _ _ hae)).mpr
          ((hy _ _ _ hab).mpr ((hy _ _ _ (join_comm _ _ _ huv)).mp hv))⟩
  · intro a b c hab
    constructor
    · intro hw u v hcu hu
      obtain ⟨bu, hbu, hv⟩ := join_assoc _ _ _ _ _ hab hcu
      exact hw bu v hv ((hx _ _ _ (join_comm _ _ _ hbu)).mp hu)
    · intro hw u v hau hu
      obtain ⟨e, _, hce⟩ := unit_join c
      have hxv := (hx _ _ _ (join_comm _ _ _ hau)).mp hu
      have hxc := (hx _ _ _ hab).mp ((hx _ _ _ hau).mpr hxv)
      have hye := hw e c hce ((hx _ _ _ (join_comm _ _ _ hce)).mpr hxc)
      exact (hy _ _ _ hau).mp ((hy _ _ _ hab).mpr hye)

theorem Join2Corable_SeparationStable :
    @SeparationStable (Model_L M) (Join2Sepcon M) (Join2Wand M) (@corable _ (Join2Corable M)) := by
  letI := Join2Corable_Normal M
  exact CorableDefinition_Join2SeparationStable (Cor := Join2Corable M)

end Unifysl.Extensions.ShallowEmbedded.ModelLanguageCorableStable
