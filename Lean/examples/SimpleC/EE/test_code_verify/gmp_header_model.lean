import SimpleC.EE.test_code_verify.gmp_array_model
import SimpleC.SL.LeanPrinterPrelude
import AUXLib.Prime
import SumLib.Sum
namespace SimpleC.EE.test_code_verify.gmp_header_model
open SimpleC.EE.test_code_verify.gmp_model
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC CoqZ
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
set_option maxHeartbeats 500000


open SimpleC.EE.test_code_verify.gmp_array_model
noncomputable def UndefStructPred__mpz_struct (x:Int):Assertion:=mpz_raw_header x 0
end SimpleC.EE.test_code_verify.gmp_header_model
