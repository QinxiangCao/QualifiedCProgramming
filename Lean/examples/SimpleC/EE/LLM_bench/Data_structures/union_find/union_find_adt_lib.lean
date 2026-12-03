import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib
namespace UnionFindADT
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
/- Public representation for the parent/rank implementation described in
   union_find.c. Clients only carry this assertion across ADT operations. -/
noncomputable def UF (uf n:Int) (repr:Int → Int):Assertion:=
  EX parent:Int, EX rank:Int, EX parents:List Int, EX ranks:List Int,
  “ uf≠0 ∧ 0≤n ∧ Zlength parents=n ∧ Zlength ranks=n ∧
    SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib.uf_abstract
      (SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib.uf_state_of n parents ranks) repr ” &&
  ((&((uf # "union_find") ->ₛ "n")) # Int |-> n) **
  ((&((uf # "union_find") ->ₛ "parent")) # Ptr |-> parent) **
  ((&((uf # "union_find") ->ₛ "rank")) # Ptr |-> rank) **
  naive_C_Rules.IntArray.full parent n parents ** naive_C_Rules.IntArray.full rank n ranks
end UnionFindADT
