import SimpleC.EE.test_code_verify.gmp_array_model
import SimpleC.EE.test_code_verify.gmp_model
import SimpleC.SL.LeanPrinterPrelude
import AUXLib.Prime
import SumLib.Sum
namespace SimpleC.EE.test_code_verify.gmp_ownership_model
open SimpleC.EE.test_code_verify.gmp_array_model
open SimpleC.EE.test_code_verify.gmp_model
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC CoqZ
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
set_option maxHeartbeats 500000



theorem arrays_distinct (a b m k:Int) (xs ys:List Int) (hm:0<m) (hk:0<k):
    mpz_array a m xs ** mpz_array b k ys |-- “a≠b”:=by
  by_cases he:a=b
  · subst b
    unfold mpz_array SimpleC.SL.SeparationLogic.AggregateRules.store_array SimpleC.SL.CommonAssertion.DerivedPredSig.store_array
    sep_apply (rec_head a 0 m xs hm)
    sep_apply (rec_head a 0 k ys hk)
    dsimp only[mpz_store,Int.zero_mul,Int.add_zero]
    unfold store_Z
    Intros ptr_b size_b cap_b ptr_a size_a cap_a
    let vars : CEnv := inferInstance
    letI : CEnv := gmp_def_h_program.ProgramCEnv vars.variable_address vars.variable_type
    have ha : store_bytes_Z SacContext.endian SacContext.rules (&((a+0*mpz_sizeof) # "__mpz_struct" ->ₛ "_mp_alloc")) 4 cap_a |-- (&((a+0*mpz_sizeof) # "__mpz_struct" ->ₛ "_mp_alloc") # Int |-> cap_a) := by
      intro st hs
      exact ⟨by assumption,hs⟩
    have hb : store_bytes_Z SacContext.endian SacContext.rules (&((a+0*mpz_sizeof) # "__mpz_struct" ->ₛ "_mp_alloc")) 4 cap_b |-- (&((a+0*mpz_sizeof) # "__mpz_struct" ->ₛ "_mp_alloc") # Int |-> cap_b) := by
      intro st hs
      exact ⟨by assumption,hs⟩
    have hd : store_bytes_Z SacContext.endian SacContext.rules (&((a+0*mpz_sizeof) # "__mpz_struct" ->ₛ "_mp_alloc")) 4 cap_a ** store_bytes_Z SacContext.endian SacContext.rules (&((a+0*mpz_sizeof) # "__mpz_struct" ->ₛ "_mp_alloc")) 4 cap_b |-- “False” := naive_C_Rules.toContext.derivable1_trans _ _ _
      (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ ha hb)
      (naive_C_Rules.dup_store_int (&((a+0*mpz_sizeof) # "__mpz_struct" ->ₛ "_mp_alloc")) cap_a cap_b)
    sep_apply hd
    entailer!
  · entailer!
theorem array_length (a n:Int) (xs:List Int):mpz_array a n xs |-- “Zlength xs=n”:=by
  exact naive_C_Rules.store_array_Zlength Int (mpz_store a) n xs
end SimpleC.EE.test_code_verify.gmp_ownership_model
