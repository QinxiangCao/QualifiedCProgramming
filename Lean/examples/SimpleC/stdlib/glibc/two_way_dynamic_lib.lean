import SimpleC.SL.LeanPrinterPrelude

namespace SimpleC.stdlib.glibc.two_way_dynamic_lib
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

noncomputable def tw_terminator (base total : Int) : Assertion :=
  ((base + total) # UChar |-> 0)
def tw_nonzero_bytes (bytes : List Int) : Prop := Forall (fun b => b ≠ 0) bytes
def tw_probe_result (total known budget result : Int) : Prop :=
  result = min (total - known) budget

end SimpleC.stdlib.glibc.two_way_dynamic_lib
