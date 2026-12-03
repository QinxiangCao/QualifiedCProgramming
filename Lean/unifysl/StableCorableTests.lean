import Unifysl.LogicGenerator.demo932.Facade
import Unifysl.Extensions.ProofTheory.Corable

namespace Unifysl.StableCorableTests
open LogicGenerator.demo932.Facade
open PropositionalLanguageNotation

universe u v
example {L : Language.{u}} [MinimumLanguage L] [AndLanguage L] [IffLanguage L]
    [IffDefinition_And_Imp L] {P : @Language.expr L → Prop} [ImpStable L P] [AndStable L P]
    (x y : @Language.expr L) : P x → P y → P (x ⟷ y) := iffp_stable x y

example {L : Language.{u}} (box : @Language.expr L → @Language.expr L) :
    (Build_ModalLanguage L box).boxp = box := rfl
example {L : Language.{u}} (op : ModalLanguage L) : @Language.expr L → @Language.expr L :=
  match op with | Build_ModalLanguage _ f => f
example {L : Language.{u}} [minL : MinimumLanguage L] [C : Corable L] [ic : ImpStable L (@corable _ C)] :
    ∀ x y : @Language.expr L, corable x → corable y → corable (x ⟶ y) :=
  @Extensions.ProofTheory.Corable.corable_impp L minL C ic
example {L : Language.{u}} [minL : MinimumLanguage L] (P : @Language.expr L → Prop)
    (c : ImpStable L P) : ImpStable L P :=
  match c with | Build_ImpStable _ _ _ h => Build_ImpStable L minL P h
example {L : Language.{u}} [s : SepconLanguage L] [w : WandLanguage L]
    (P : @Language.expr L → Prop) (c : SeparationStable L P) : SeparationStable L P :=
  match c with | Build_SeparationStable _ _ _ _ h₁ h₂ => Build_SeparationStable L s w P h₁ h₂

-- The generated module exposes closure at arbitrary, independent model and quantifier levels.
section
variable (ctx : Context.{u,v}) (x y : ctx.expr) (hx : ctx.corable x) (hy : ctx.corable y)
example : ctx.corable (ctx.impp x y) := ctx.impp_stable x y hx hy
example : ctx.corable (ctx.andp x y) := ctx.andp_stable x y hx hy
example : ctx.corable (ctx.orp x y) := ctx.orp_stable x y hx hy
example : ctx.corable (ctx.sepcon x y) := ctx.sepcon_stable x y hx hy
example : ctx.corable (ctx.wand x y) := ctx.wand_stable x y hx hy
example : ctx.corable ctx.falsep := ctx.falsep_stable
example : ctx.corable (ctx.impp x y) := ctx.corable_impp x y hx hy
example : ctx.corable (ctx.andp x y) := ctx.corable_andp x y hx hy
example : ctx.corable (ctx.orp x y) := ctx.corable_orp x y hx hy
example : ctx.corable (ctx.iffp x y) := ctx.corable_iffp x y hx hy
example : ctx.corable (ctx.sepcon x y) := ctx.corable_sepcon x y hx hy
example : ctx.corable (ctx.wand x y) := ctx.corable_wand x y hx hy
example : ctx.corable ctx.falsep := ctx.corable_falsep
end

#print axioms LogicGenerator.demo932.LogicTheoremSig.corable_iffp
#print axioms LogicGenerator.demo932.LogicTheoremSig.corable_sepcon
#print axioms LogicGenerator.demo932.LogicTheoremSig.corable_wand
end Unifysl.StableCorableTests
