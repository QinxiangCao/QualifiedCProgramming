import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.SL.LeanPrinterPrelude
import AUXLib.Prime
import SumLib.Sum
namespace SimpleC.EE.test_code_verify.gmp_model
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC CoqZ
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
set_option maxHeartbeats 500000

def UINT_MOD:Int:=4294967296
def same_sign (a b:Int):Prop:=(0≤a ∧ 0≤b) ∨ (a<0 ∧ b<0)
def list_to_Z (base:Int) (data:List Int):Int:=
  ((List.range data.length).map (fun i=>data.getD i 0*base^i)).sum
def list_within_bound (base:Int):List Int→Prop
  | []=>True
  | x::xs=>0≤x ∧ x<base ∧ list_within_bound base xs
noncomputable def mpd_store_Z_compact (base ptr n size:Int):Assertion:=
  EX data:List Int,
    “list_to_Z base data=n ∧ data.getLastD 1≥1 ∧ list_within_bound base data” &&
    “size=Zlength data” && naive_C_Rules.UIntArray.full ptr (Zlength data) data
noncomputable def store_Z [programVariables : CEnv] (x n:Int):Assertion:=
  letI : CEnv := gmp_def_h_program.ProgramCEnv
    programVariables.variable_address programVariables.variable_type
  EX ptr:Int,EX size:Int,EX cap:Int,
    “|size|≤cap” && “same_sign n size” &&
    mpd_store_Z_compact UINT_MOD ptr |n| |size| ** naive_C_Rules.UIntArray.undef_seg ptr |size| cap **
    (&(x # "__mpz_struct" ->ₛ "_mp_size") # Int |-> size) **
    (&(x # "__mpz_struct" ->ₛ "_mp_alloc") # Int |-> cap) **
    (&(x # "__mpz_struct" ->ₛ "_mp_d") # Ptr |-> ptr)
def mod_congruent (p x y:Int):Prop:=x%p=y%p
def mod_norm_spec (p x r:Int):Prop:=0<p ∧ (0≤r ∧ r<p) ∧ mod_congruent p r x
def mod_inverse_spec (p a inv:Int):Prop:=0<p ∧ (0≤a ∧ a<p) ∧ (0≤inv ∧ inv<p) ∧ (a*inv)%p=1%p
end SimpleC.EE.test_code_verify.gmp_model
