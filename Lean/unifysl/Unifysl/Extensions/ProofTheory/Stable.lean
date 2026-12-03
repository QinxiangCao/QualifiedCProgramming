import Unifysl.ModalLogic.Syntax
import Unifysl.PropositionalLogic.ProofTheory.TheoryOfPropositionalConnectives
import Unifysl.SeparationLogic.Syntax

namespace Unifysl

open PropositionalLanguageNotation SeparationLogicNotation Relation_ext

class ImpStable (L : Language.{u}) [MinimumLanguage L] (stable : @Language.expr L → Prop) : Prop where
  impp_stable : ∀ x y, stable x → stable y → stable (x ⟶ y)

class AndStable (L : Language.{u}) [AndLanguage L] (stable : @Language.expr L → Prop) : Prop where
  andp_stable : ∀ x y, stable x → stable y → stable (x && y)

class OrStable (L : Language.{u}) [OrLanguage L] (stable : @Language.expr L → Prop) : Prop where
  orp_stable : ∀ x y, stable x → stable y → stable (x || y)

class FalseStable (L : Language.{u}) [FalseLanguage L] (stable : @Language.expr L → Prop) : Prop where
  falsep_stable : stable FF

class StableProperIff (L : Language.{u}) [IffLanguage L] (Gamma : Provable L)
    (stable : @Language.expr L → Prop) : Prop where
  stable_proper_iffp : Proper ((fun x y => @provable L Gamma (x ⟷ y)) ==> Iff) stable

attribute [instance] StableProperIff.stable_proper_iffp

class ModalStable (L : Language.{u}) [ModalLanguage L] (stable : @Language.expr L → Prop) : Prop where
  boxp_stable : ∀ x, stable x → stable (boxp x)

class ModalAbsorbStable (L : Language.{u}) [MinimumLanguage L] [ModalLanguage L]
    (Gamma : Provable L) (stable : @Language.expr L → Prop) : Prop where
  boxp_absorb_stable : ∀ x, stable x → @provable L Gamma (x ⟶ boxp x)

class SeparationStable (L : Language.{u}) [SepconLanguage L] [WandLanguage L]
    (stable : @Language.expr L → Prop) : Prop where
  sepcon_stable : ∀ x y, stable x → stable y → stable (x * y)
  wand_stable : ∀ x y, stable x → stable y → stable (x -* y)

class SeparationAbsorbStable (L : Language.{u}) [MinimumLanguage L] [AndLanguage L] [IffLanguage L] [SepconLanguage L]
    (Gamma : Provable L) (stable : @Language.expr L → Prop) : Prop where
  stable_andp_sepcon1 : ∀ x y z, stable x → @provable L Gamma (((x && y) * z) ⟷ (x && (y * z)))

@[match_pattern] abbrev Build_ImpStable (L : Language.{u})
    (minL : MinimumLanguage L)
    (stable : @Language.expr L → Prop) :=
  @ImpStable.mk L minL stable

@[match_pattern] abbrev Build_AndStable (L : Language.{u})
    (andpL : AndLanguage L)
    (stable : @Language.expr L → Prop) :=
  @AndStable.mk L andpL stable

@[match_pattern] abbrev Build_OrStable (L : Language.{u})
    (orpL : OrLanguage L)
    (stable : @Language.expr L → Prop) :=
  @OrStable.mk L orpL stable

@[match_pattern] abbrev Build_FalseStable (L : Language.{u})
    (falsepL : FalseLanguage L)
    (stable : @Language.expr L → Prop) :=
  @FalseStable.mk L falsepL stable

@[match_pattern] abbrev Build_StableProperIff (L : Language.{u})
    (iffpL : IffLanguage L) (Gamma : Provable L)
    (stable : @Language.expr L → Prop) :=
  @StableProperIff.mk L iffpL Gamma stable

@[match_pattern] abbrev Build_ModalStable (L : Language.{u})
    (mL : ModalLanguage L)
    (stable : @Language.expr L → Prop) :=
  @ModalStable.mk L mL stable

@[match_pattern] abbrev Build_ModalAbsorbStable (L : Language.{u})
    (minL : MinimumLanguage L) (mL : ModalLanguage L) (Gamma : Provable L)
    (stable : @Language.expr L → Prop) :=
  @ModalAbsorbStable.mk L minL mL Gamma stable

@[match_pattern] abbrev Build_SeparationStable (L : Language.{u})
    (sepconL : SepconLanguage L) (wandL : WandLanguage L)
    (stable : @Language.expr L → Prop) :=
  @SeparationStable.mk L sepconL wandL stable

@[match_pattern] abbrev Build_SeparationAbsorbStable (L : Language.{u})
    (minL : MinimumLanguage L) (andpL : AndLanguage L) (iffpL : IffLanguage L) (sepconL : SepconLanguage L) (Gamma : Provable L)
    (stable : @Language.expr L → Prop) :=
  @SeparationAbsorbStable.mk L minL andpL iffpL sepconL Gamma stable

export ImpStable (impp_stable)
export AndStable (andp_stable)
export OrStable (orp_stable)
export FalseStable (falsep_stable)
export StableProperIff (stable_proper_iffp)
export ModalStable (boxp_stable)
export ModalAbsorbStable (boxp_absorb_stable)
export SeparationStable (sepcon_stable wand_stable)
export SeparationAbsorbStable (stable_andp_sepcon1)

theorem iffp_stable {L : Language.{u}} [MinimumLanguage L] [AndLanguage L] [IffLanguage L]
    {stable : @Language.expr L → Prop} [ImpStable L stable] [AndStable L stable]
    [IffDefinition_And_Imp L] (x y : @Language.expr L) (hx : stable x) (hy : stable y) :
    stable (x ⟷ y) := by
  rw [IffDefinition_And_Imp.andp_impp2iffp]
  exact andp_stable _ _ (impp_stable x y hx hy) (impp_stable y x hy hx)

theorem truep_stable {L : Language.{u}} [MinimumLanguage L] [FalseLanguage L] [TrueLanguage L]
    {stable : @Language.expr L → Prop} [ImpStable L stable] [FalseStable L stable]
    [TrueDefinition_False_Imp L] : stable TT := by
  rw [TrueDefinition_False_Imp.falsep_impp2truep]
  exact impp_stable _ _ (falsep_stable (L := L)) (falsep_stable (L := L))

end Unifysl
