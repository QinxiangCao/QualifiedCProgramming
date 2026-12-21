import SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.gmp_model
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_create_inverse_coefficients_gmp_return_wit_1 : Prop :=  (
forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (zf > (0 : Int))) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  (store_Z retval_2 (zp - zf))
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** ((inverse_scale) # Ptr |-> (retval))
  ** ((inverse_factor) # Ptr |-> (retval_2))
|--
  EX si : Int, EX fi : Int, EX zi : Int, EX zback : Int,
  “ (si ≠ (0 : Int)) ” &&
  “ (fi ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec zp zs zi) ” &&
  “ ((0 : Int) <= zi) ” &&
  “ (zi < zp) ” &&
  “ ((0 : Int) <= zback) ” &&
  “ (zback < zp) ” &&
  “ ((Z.rem (zf + zback) zp) = (0 : Int)) ” &&
  “ ((zf = (0 : Int)) -> (zback = (0 : Int))) ” &&
  “ ((zf ≠ (0 : Int)) -> (zback = (zp - zf))) ”
  &&  (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |-> (si))
  ** ((inverse_factor) # Ptr |-> (fi))
  ** (store_Z si zi)
  ** (store_Z fi zback)
) ∨
(
forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (zf > (0 : Int))) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  TT && emp 
|--
  “ ((Z.rem (zf + (zp - zf)) zp) = (0 : Int)) ” &&
  “ (inv < zp) ” &&
  “ ((0 : Int) <= inv) ”
  &&  emp
)

theorem proof_of_create_inverse_coefficients_gmp_return_wit_1 : SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_goal.create_inverse_coefficients_gmp_return_wit_1 := by
  change canonical_create_inverse_coefficients_gmp_return_wit_1
  unfold canonical_create_inverse_coefficients_gmp_return_wit_1
  right
  intro zs zf zp scale factor p inverse_scale inverse_factor retval retval_2 inv retval_3 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro st hh
  have hr:Z.rem (zf+(zp-zf)) zp=0:=by
    rw[show zf+(zp-zf)=zp from by omega]
    exact Int.tmod_self
  exact ⟨hr,H4.2.2.1.2,H4.2.2.1.1,hh.2⟩

private noncomputable def canonical_create_inverse_coefficients_gmp_return_wit_2 : Prop :=  (
forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (zf = (0 : Int))) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  (store_Z factor zf)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** (store_Z p zp)
  ** (store_Z retval_2 (0 : Int))
  ** ((inverse_scale) # Ptr |-> (retval))
  ** ((inverse_factor) # Ptr |-> (retval_2))
|--
  EX si : Int, EX fi : Int, EX zi : Int, EX zback : Int,
  “ (si ≠ (0 : Int)) ” &&
  “ (fi ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec zp zs zi) ” &&
  “ ((0 : Int) <= zi) ” &&
  “ (zi < zp) ” &&
  “ ((0 : Int) <= zback) ” &&
  “ (zback < zp) ” &&
  “ ((Z.rem (zf + zback) zp) = (0 : Int)) ” &&
  “ ((zf = (0 : Int)) -> (zback = (0 : Int))) ” &&
  “ ((zf ≠ (0 : Int)) -> (zback = (zp - zf))) ”
  &&  (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |-> (si))
  ** ((inverse_factor) # Ptr |-> (fi))
  ** (store_Z si zi)
  ** (store_Z fi zback)
) ∨
(
forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (zf = (0 : Int))) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  TT && emp 
|--
  “ ((Z.rem ((0 : Int) + (0 : Int)) zp) = (0 : Int)) ” &&
  “ (inv < zp) ” &&
  “ ((0 : Int) <= inv) ”
  &&  emp
)

theorem proof_of_create_inverse_coefficients_gmp_return_wit_2 : SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_goal.create_inverse_coefficients_gmp_return_wit_2 := by
  change canonical_create_inverse_coefficients_gmp_return_wit_2
  unfold canonical_create_inverse_coefficients_gmp_return_wit_2
  right
  intro zs zf zp scale factor p inverse_scale inverse_factor retval retval_2 inv retval_3 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro st hh
  have hr:Z.rem (0+0) zp=0:=by
    exact Int.zero_tmod zp
  exact ⟨hr,H4.2.2.1.2,H4.2.2.1.1,hh.2⟩

end SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_proof_manual
