import SimpleC.SL.UnifyslBridge
import Unifysl.PropositionalLogic.ProofTheory.TheoryOfPropositionalConnectives
import Unifysl.PropositionalLogic.ProofTheory.ProofTheoryPatterns
import Unifysl.SeparationLogic.ProofTheory.IterSepcon

namespace UnifyslBridgeTests

open Unifysl

instance natLeRight_unifysl_congr (k : Nat) :
    Relation_ext.Proper
      (Relation_ext.respectful Nat.le implRel)
      (Nat.le k) where
  proper := by
    intro a b hab hka
    exact Nat.le_trans hka hab

instance : AUXLib.Reflexive Nat.le where
  refl := Nat.le_refl

example (k : Nat) :
    AUXLib.Proper
      (Relation_ext.respectful Nat.le implRel)
      (Nat.le k) :=
  SimpleC.SL.UnifyslBridge.auxProperOfUnifyslProper inferInstance

example (k : Nat) :
    AUXLib.ProperFunction Nat.le (Nat.le k) implRel := inferInstance

example : AUXLib.ForwardTransport implRel := inferInstance

example {L : Language} [Gamma : Derivable1 L] [BD : BasicDeduction L Gamma] :
    AUXLib.ProperFunction
      (AUXLib.flipRel (derivable1 (L := L)))
      (derivable1 (L := L))
      (Relation_ext.respectful (derivable1 (L := L)) implRel) := inferInstance

example {L : Language} [Gamma : LogicEquiv L] [BE : BasicLogicEquiv L Gamma]
    (x : @Language.expr L) :
    AUXLib.ProperFunction
      (logic_equiv (L := L))
      (logic_equiv (L := L) x)
      implRel := inferInstance

example {L : Language} [Gamma : Derivable1 L] [_BD : BasicDeduction L Gamma]
    (x1 x2 y1 y2 : @Language.expr L)
    (hx : derivable1 (L := L) x1 x2)
    (hy : derivable1 (L := L) y1 y2)
    (hmid : derivable1 (L := L) x2 y1) :
    derivable1 (L := L) x1 y2 := by
  rel_rw [← hy]
  rel_rw [← hmid]
  exact hx

example {L : Language} [Gamma : Derivable1 L] [_BD : BasicDeduction L Gamma]
    (x1 x2 y : @Language.expr L)
    (hx : derivable1 (L := L) x1 x2)
    (hmid : derivable1 (L := L) x2 y) :
    derivable1 (L := L) x1 y := by
  rel_rw [hx]
  exact hmid

example {L : Language} [Gamma : Derivable1 L] [_BD : BasicDeduction L Gamma]
    (x1 x2 y : @Language.expr L)
    (_hx : derivable1 (L := L) x1 x2)
    (_hleft : derivable1 (L := L) x1 y) : True := by
  fail_if_success rel_rw [_hx] at _hleft
  trivial

example {L : Language} [Gamma : Derivable1 L] [BD : BasicDeduction L Gamma]
    (x1 x2 y : @Language.expr L)
    (hx : derivable1 (L := L) x1 x2)
    (hmid : derivable1 (L := L) x2 y) :
    derivable1 (L := L) x1 y := by
  rel_rw [← hx] at hmid
  exact hmid

example {L : Language} [ShallowExistsLanguage L]
    [Gamma : Derivable1 L] [BasicDeduction L Gamma]
    [ShallowExistsDeduction L Gamma] (A : Type) :
    AUXLib.ProperFunction
      (AUXLib.pointwise_relation A (derivable1 (L := L)))
      (@exp L _ A) (derivable1 (L := L)) := inferInstance

example {L : Language} [ShallowForallLanguage L]
    [Gamma : Derivable1 L] [BasicDeduction L Gamma]
    [ShallowForallDeduction L Gamma] (A : Type) :
    AUXLib.ProperFunction
      (AUXLib.pointwise_relation A (derivable1 (L := L)))
      (@allp L _ A) (derivable1 (L := L)) := inferInstance

example {L : Language} [ShallowExistsLanguage L]
    [Gamma : Derivable1 L] [BasicDeduction L Gamma]
    [ShallowExistsDeduction L Gamma]
    {A : Type} (P Q : @Language.expr L)
    (h : derivable1 (L := L) P Q) :
    derivable1 (L := L) (exp (fun _ : A => P)) (exp (fun _ : A => Q)) := by
  rel_rw [h]
  exact derivable1_refl (exp (fun _ : A => Q))

example {L : Language} [ShallowForallLanguage L]
    [Gamma : Derivable1 L] [BasicDeduction L Gamma]
    [ShallowForallDeduction L Gamma]
    {A : Type} (P Q : @Language.expr L)
    (h : derivable1 (L := L) P Q) :
    derivable1 (L := L) (allp (fun _ : A => P)) (allp (fun _ : A => Q)) := by
  rel_rw [h]
  exact derivable1_refl (allp (fun _ : A => Q))

example {L : Language} [ShallowExistsLanguage L] [ShallowForallLanguage L]
    [Gamma : Derivable1 L] [BasicDeduction L Gamma]
    [ShallowExistsDeduction L Gamma] [ShallowForallDeduction L Gamma]
    {A B : Type} (P Q : A -> B -> @Language.expr L)
    (h : forall x y, derivable1 (L := L) (P x y) (Q x y)) :
    derivable1 (L := L)
      (exp (fun x => allp (fun y => P x y)))
      (exp (fun x => allp (fun y => Q x y))) := by
  rel_rw [h]
  exact derivable1_refl (exp (fun x => allp (fun y => Q x y)))

example {L : Language} [ShallowExistsLanguage L]
    [GammaD : Derivable1 L] [BasicDeduction L GammaD]
    [ShallowExistsDeduction L GammaD]
    [GammaE : LogicEquiv L] [EquivDerivable1 L GammaD GammaE]
    (A : Type) :
    AUXLib.ProperFunction
      (AUXLib.pointwise_relation A (logic_equiv (L := L)))
      (@exp L _ A) (logic_equiv (L := L)) := inferInstance

example {L : Language} [ShallowExistsLanguage L]
    [GammaD : Derivable1 L] [BasicDeduction L GammaD]
    [ShallowExistsDeduction L GammaD]
    [GammaE : LogicEquiv L] [BasicLogicEquiv L GammaE]
    [EquivDerivable1 L GammaD GammaE]
    {A : Type} (P Q : @Language.expr L)
    (h : logic_equiv (L := L) P Q) :
    logic_equiv (L := L)
      (exp (fun _ : A => P)) (exp (fun _ : A => Q)) := by
  rel_rw [← h]
  exact logic_equiv_refl (exp (fun _ : A => P))

example {A : Type} (P Q : A -> Prop)
    (h : forall x, implRel (P x) (Q x)) :
    (forall x, P x) -> forall x, Q x := by
  rel_rw [h]
  exact fun hQ => hQ

open LogicGenerator.demo932

example (ctx : Facade.Context.{0, 0}) (A : Type) :
    AUXLib.ProperFunction
      (AUXLib.pointwise_relation A ctx.derivable1)
      (ctx.exp A) ctx.derivable1 := inferInstance

example (ctx : Facade.Context.{0, 0}) (A : Type) :
    AUXLib.ProperFunction
      (AUXLib.pointwise_relation A ctx.logic_equiv)
      (ctx.allp A) ctx.logic_equiv := inferInstance

-- Keep the source one-way Proper relations selectable alongside the Iff adapters.
example (ctx : Facade.Context.{0, 0}) :
    AUXLib.Proper
      (AUXLib.respectful (AUXLib.flipRel ctx.logic_equiv)
        (AUXLib.respectful ctx.logic_equiv Unifysl.implRel))
      ctx.derivable1 := inferInstance

example (ctx : Facade.Context.{0, 0}) :
    AUXLib.Proper
      (AUXLib.respectful ctx.logic_equiv
        (AUXLib.respectful ctx.logic_equiv Unifysl.implRel))
      ctx.logic_equiv := inferInstance

example (ctx : Facade.Context.{0, 0}) :
    AUXLib.Proper
      (AUXLib.respectful (AUXLib.flipRel ctx.logic_equiv)
        (AUXLib.respectful ctx.logic_equiv Iff))
      ctx.derivable1 := inferInstance

example (ctx : Facade.Context.{0, 0}) :
    AUXLib.Proper
      (AUXLib.respectful ctx.logic_equiv
        (AUXLib.respectful ctx.logic_equiv Iff))
      ctx.logic_equiv := inferInstance

example (ctx : Facade.Context.{0, 0}) (P Q R : ctx.expr)
    (hQR : ctx.logic_equiv Q R) (hPR : ctx.derivable1 P R) :
    ctx.derivable1 P Q := by
  rel_rw [hQR]
  exact hPR

example (ctx : Facade.Context.{0, 0}) {A : Type} (P Q : ctx.expr)
    (h : ctx.derivable1 P Q) :
    ctx.derivable1 (ctx.exp A (fun _ => P)) (ctx.exp A (fun _ => Q)) := by
  rel_rw [h]
  exact ctx.derivable1_refl (ctx.exp A (fun _ => Q))

example (ctx : Facade.Context.{0, 0})
    (P Q R S T : ctx.expr) (hPQ : ctx.logic_equiv P Q)
    (h : ctx.derivable1 (ctx.sepcon (ctx.andp Q R) S) T) :
    ctx.derivable1 (ctx.sepcon (ctx.andp P R) S) T := by
  rel_rw [hPQ]
  exact h

end UnifyslBridgeTests

namespace UnifyslSourceUpdateTests

open Unifysl
open PropositionalLanguageNotation SeparationLogicNotation

universe u

-- These contracts deliberately supply only the source's required interfaces.
section Distribution
variable {L : Language.{u}} [MinimumLanguage L] [AndLanguage L] [OrLanguage L] [IffLanguage L]
variable [G : Provable L] [MinimumAxiomatization L G] [AndAxiomatization L G]
variable [OrAxiomatization L G] [IffAxiomatization L G]
variable [D : Derivable1 L] [E : LogicEquiv L]
variable [Derivable1FromProvable L G D] [EquivDerivable1 L D E]

example (x y z : @Language.expr L) : logic_equiv ((x || y) && z) ((x && z) || (y && z)) :=
  logic_equiv_andp_orp_distr_l x y z
example (x y z : @Language.expr L) : logic_equiv (x && (y || z)) ((x && y) || (x && z)) :=
  logic_equiv_andp_orp_distr_r x y z
end Distribution

section IffDefinition
variable {L : Language.{u}} [MinimumLanguage L] [AndLanguage L] [IffLanguage L]
variable [D : Derivable1 L] [BasicDeduction L D] [AndDeduction L D]
variable [ImpAndAdjointDeduction L D] [IffDefinition_And_Imp L]

example : IffDeduction L D := IffDefinitionAndImp2IffDeduction
example (x y z : @Language.expr L) (hy : x |-- y) (hz : x |-- z) : x |-- (y && z) :=
  AndDeduction.derivable1s_andp_intros x y z hy hz
end IffDefinition

section IterSepcon
variable {L : Language.{u}} [SepconLanguage L] [EmpLanguage L] [IterSepconLanguage L]
variable [D : Derivable1 L] [E : LogicEquiv L] [BasicDeduction L D]
variable [EquivDerivable1 L D E] [IterSepconDeduction_left L D]

example : logic_equiv (iter_sepcon (L := L) []) emp := logic_equiv_iter_sepcon_nil
example [SepconDeduction L D] [EmpDeduction L D] (x : @Language.expr L) :
    logic_equiv (iter_sepcon [x]) x := logic_equiv_iter_sepcon_single x
end IterSepcon

section Corable
variable {L : Language.{u}} [MinimumLanguage L] [AndLanguage L] [IffLanguage L] [SepconLanguage L]
variable [G : Provable L] [MinimumAxiomatization L G] [IffAxiomatization L G]
variable [C : Corable L] [Corable_withAxiomatization L G C]
variable [D : Derivable1 L] [E : LogicEquiv L]
variable [Derivable1FromProvable L G D] [EquivDerivable1 L D E]

example (P Q R : @Language.expr L) (h : corable P) :
    logic_equiv ((P && Q) * R) (P && (Q * R)) := logic_equiv_corable_andp_sepcon1 P Q R h
end Corable

section Model
open Unifysl.GeneralLogic.ShallowEmbedded.ModelLanguage (Model_L Derivable1Definition_Model)
open Unifysl.MinimumLogic.ShallowEmbedded.ModelLanguageMinimumLogic (ImppDefinition_Model)
open Unifysl.PropositionalLogic.ShallowEmbedded.ModelLanguagePropositionalLogic
  (Model2IffDeduction IffpDefinition_Model Model2Falsep FalsepDefinition_Model Model2Falsep_Normal)
open Unifysl.SeparationLogic.ShallowEmbedded.ModelLanguageSeparationLogic
  (Join2Corable CorableDefinition_Join Join2Corable_Normal CorableDefinition_Join2CoqPropCorable)
open Unifysl.MetaLogicInj.ShallowEmbedded.ModelLanguageMetaLogic (CoqPropDefinition_Model)

example (M : Model.{u}) [m : MinimumLanguage (Model_L M)] [ImppDefinition_Model m]
    [i : IffLanguage (Model_L M)] [IffpDefinition_Model i]
    [D : Derivable1 (Model_L M)] [Derivable1Definition_Model D] :
    IffDeduction (Model_L M) D := Model2IffDeduction M

example (M : Model.{u}) : FalsepDefinition_Model (Model2Falsep M) := Model2Falsep_Normal M
example (M : Model.{u}) [Join (@Model.model M)] :
    CorableDefinition_Join (Join2Corable M) := Join2Corable_Normal M

example (M : Model.{u}) [Join (@Model.model M)]
    [p : CoqPropLanguage (Model_L M)] [CoqPropDefinition_Model p]
    [C : Corable (Model_L M)] [CorableDefinition_Join C] :
    CoqPropCorable (Model_L M) C := CorableDefinition_Join2CoqPropCorable M
end Model

section Interface
open Unifysl.LogicGenerator.demo932
variable {N : LanguageSig.{u}} {DN : DerivedNamesSig N} {R : PrimitiveRuleSig N DN}

example (T : LogicTheoremSig.{u, 0} N DN R) (P Q S : N.expr)
    (h : DerivedNamesSig.corable DN S) :
    DerivedNamesSig.provable DN (DerivedNamesSig.iffp DN
      (DerivedNamesSig.sepcon DN P (DerivedNamesSig.andp DN Q S))
      (DerivedNamesSig.andp DN S (DerivedNamesSig.sepcon DN P Q))) := T.corable_sepcon_andp2 P Q S h

example (T : LogicTheoremSig.{u, 0} N DN R) (x : N.expr) (xs : List N.expr) :
    DerivedNamesSig.logic_equiv DN (DerivedNamesSig.iter_sepcon DN (x :: xs))
      (DerivedNamesSig.sepcon DN x (DerivedNamesSig.iter_sepcon DN xs)) :=
  T.logic_equiv_iter_sepcon_cons x xs
end Interface

#print axioms logic_equiv_iter_sepcon_cons
#print axioms logic_equiv_corable_andp_sepcon1
#print axioms Unifysl.SeparationLogic.ShallowEmbedded.ModelLanguageSeparationLogic.Join2Corable_CorableAxiomatization

end UnifyslSourceUpdateTests
