import SimpleC.stdlib.glibc.strstr_lib
import SimpleC.stdlib.glibc.two_way_dynamic_lib

namespace SimpleC.stdlib.glibc.strstr_tw_bridge_lib
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

noncomputable def gs_piece (base : Int) (b : List Int) (lo hi : Int) : Assertion :=
  naive_C_Rules.UCharArray.seg base lo hi (sublist lo hi b)
noncomputable def gs_tw_frame (base len : Int) (b : List Int) (ho hl no nl : Int) : Assertion :=
  if ho < no then
    gs_piece base b 0 ho ** gs_piece base b (ho + hl + 1) no ** gs_piece base b (no + nl) len
  else
    gs_piece base b 0 no ** gs_piece base b (no + nl) ho ** gs_piece base b (ho + hl + 1) len

end SimpleC.stdlib.glibc.strstr_tw_bridge_lib
