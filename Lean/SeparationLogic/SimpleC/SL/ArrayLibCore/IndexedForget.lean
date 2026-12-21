import SimpleC.SL.ArrayLibCore.General

namespace SimpleC.SL.CommonAssertion.DerivedPredSig

open AUXLib
open SimpleC.SL.CommonAssertion.DerivedPredSig
open Unifysl.LogicGenerator.demo932

/- Forgetting values is a property of index folding, independent of cells,
   address layout, byte count, architecture, and endian configuration. -/
private theorem indexed_seg_forget_length (CRules : SeparationLogicSig)
    {A : Type} (P : Int → A → CRules.expr) (U : Int → CRules.expr)
    (forget : ∀ i a, CRules.derivable1 (P i a) (U i))
    (lo hi : Int) (values : List A) :
    CRules.derivable1 (indexed_seg CRules P lo hi values)
      (indexed_undef_seg CRules U lo hi values.length) := by
  induction values generalizing lo with
  | nil =>
      exact CRules.toContext.derivable1_refl _
  | cons a values ih =>
      exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (forget lo a) (ih (lo + 1))

theorem indexed_seg_to_undef_seg (CRules : SeparationLogicSig)
    {A : Type} (P : Int → A → CRules.expr) (U : Int → CRules.expr)
    (forget : ∀ i a, CRules.derivable1 (P i a) (U i))
    (lo hi : Int) (values : List A) :
    CRules.derivable1 (indexed_seg CRules P lo hi values)
      (indexed_undef_seg CRules U lo hi (hi - lo).toNat) := by
  intro state hs
  have hlen := SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.store_array_rec_length
    CRules A P lo hi values state hs
  change Int.ofNat values.length = hi - lo at hlen
  have hcount : (hi - lo).toNat = values.length := by
    rw [← hlen]
    simp
  rw [hcount]
  exact indexed_seg_forget_length CRules P U forget lo hi values state hs

theorem indexed_full_to_undef_full (CRules : SeparationLogicSig)
    {A : Type} {P : Int → A → CRules.expr} {U : Int → CRules.expr}
    (forget : ∀ i a, CRules.derivable1 (P i a) (U i))
    (n : Int) (values : List A) :
    CRules.derivable1 (indexed_full CRules P n values)
      (indexed_undef_full CRules U n) := by
  simpa only [indexed_full, indexed_undef_full, Int.sub_zero] using
    indexed_seg_to_undef_seg CRules P U forget 0 n values

end SimpleC.SL.CommonAssertion.DerivedPredSig
