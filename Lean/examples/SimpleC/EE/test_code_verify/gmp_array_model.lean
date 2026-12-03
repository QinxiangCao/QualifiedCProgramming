import SimpleC.EE.test_code_verify.gmp_model
import SimpleC.SL.LeanPrinterPrelude
import AUXLib.Prime
import SumLib.Sum
namespace SimpleC.EE.test_code_verify.gmp_array_model
open SimpleC.EE.test_code_verify.gmp_model
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC CoqZ
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
set_option maxHeartbeats 500000


noncomputable def mpz_sizeof:Int:=sizeof(struct "__mpz_struct")
/-- The same 32-bit mini-gmp ABI assumption as Rocq's `GeGmpArray.sizeof_mpz_struct`:
    two 4-byte ints and one 4-byte pointer. The current printer names the struct
    directly. This is a layout assumption, not a proved program obligation. -/
axiom sizeof_mpz_struct : sizeof(struct "__mpz_struct") = 12

theorem mpz_sizeof_eq_12 : mpz_sizeof = 12 := sizeof_mpz_struct

noncomputable def mpz_store (base i z:Int):Assertion:=store_Z (base+i*mpz_sizeof) z
noncomputable abbrev store_array_rec {A:Type}:=naive_C_Rules.store_array_rec (A:=A)
noncomputable def mpz_array (base n:Int) (xs:List Int):Assertion:=naive_C_Rules.store_array mpz_store base n xs
noncomputable def mpz_missing_i (base i lo hi:Int) (xs:List Int):Assertion:=
  naive_C_Rules.store_array_missing_i_rec mpz_store base i lo hi xs
noncomputable def mpz_raw_header (base i:Int):Assertion:=
  (&((base+i*mpz_sizeof) # "__mpz_struct" ->ₛ "_mp_alloc") # Int |->_) **
  (&((base+i*mpz_sizeof) # "__mpz_struct" ->ₛ "_mp_size") # Int |->_) **
  (&((base+i*mpz_sizeof) # "__mpz_struct" ->ₛ "_mp_d") # Ptr |->_)
noncomputable def mpz_raw_range (base lo hi:Int):Assertion:=
  naive_C_Rules.store_undef_array_rec mpz_raw_header base lo hi (hi-lo).toNat

theorem raw_snoc_rec (count:Nat) (base lo hi:Int) (hhi:hi=lo+count):
    naive_C_Rules.store_undef_array_rec mpz_raw_header base lo hi count ** mpz_raw_header base hi |--
      naive_C_Rules.store_undef_array_rec mpz_raw_header base lo (hi+1) (count+1):=by
  induction count generalizing lo with
  | zero=>
    have he:hi=lo:=by omega
    rw[he]
    change (“lo=lo” && emp) ** mpz_raw_header base lo |--
      mpz_raw_header base lo ** (“lo+1=lo+1” && emp)
    entailer!
  | succ count ih=>
    change (mpz_raw_header base lo ** naive_C_Rules.store_undef_array_rec mpz_raw_header base (lo+1) hi count) **
      mpz_raw_header base hi |--
      mpz_raw_header base lo ** naive_C_Rules.store_undef_array_rec mpz_raw_header base (lo+1) (hi+1) (count+1)
    have hh:=ih (lo+1) (by omega)
    have ha:(mpz_raw_header base lo ** naive_C_Rules.store_undef_array_rec mpz_raw_header base (lo+1) hi count) ** mpz_raw_header base hi |--
        mpz_raw_header base lo ** (naive_C_Rules.store_undef_array_rec mpz_raw_header base (lo+1) hi count ** mpz_raw_header base hi):=by cancel
    exact naive_C_Rules.toContext.derivable1_trans _ _ _ ha
      (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ (fun _ h=>h) hh)
theorem raw_snoc (base i:Int) (hi:0≤i):mpz_raw_range base 0 i ** mpz_raw_header base i |-- mpz_raw_range base 0 (i+1):=by
  unfold mpz_raw_range
  simp only[Int.sub_zero]
  rw[show (i+1).toNat=i.toNat+1 from by omega]
  exact raw_snoc_rec i.toNat base 0 i (by omega)
theorem raw_empty (base:Int):emp |-- mpz_raw_range base 0 0:=fun _ h=>⟨rfl,h⟩
theorem array_empty (base:Int) (xs:List Int):mpz_array base 0 xs |-- emp:=by
  unfold mpz_array SimpleC.SL.SeparationLogic.AggregateRules.store_array SimpleC.SL.CommonAssertion.DerivedPredSig.store_array
  sep_apply (naive_C_Rules.store_array_rec_nil Int mpz_store base 0 xs)
  entailer!
theorem rec_empty (base lo:Int) (xs:List Int):store_array_rec mpz_store base lo lo xs |-- emp:=by
  sep_apply (naive_C_Rules.store_array_rec_nil Int mpz_store base lo xs)
  entailer!
theorem rec_head (base lo hi:Int) (xs:List Int) (hb:lo<hi):
    store_array_rec mpz_store base lo hi xs |--
      mpz_store base lo (Znth 0 xs 0) ** store_array_rec mpz_store base (lo+1) hi (sublist 1 (hi-lo) xs):=by
  have hlen:=naive_C_Rules.store_array_rec_Zlength Int mpz_store base lo hi xs
  intro st hh
  have hl:Zlength xs=hi-lo:=hlen st hh
  cases xs with
  | nil=>simp only[Zlength_nil] at hl;omega
  | cons x xs=>
    have he:sublist 1 (hi-lo) (x::xs)=xs:=by
      have hxs:hi-lo=(Zlength xs)+1:=by rw[Zlength_cons] at hl;omega
      rw[hxs]
      change ((x::xs).take (Zlength xs+1).toNat).drop 1=xs
      rw[show (Zlength xs+1).toNat=(x::xs).length from by simp only[Zlength,List.length_cons,Int.ofNat_eq_coe];omega,List.take_length]
      rfl
    rw[he]
    exact hh

theorem raw_head (base lo hi : Int) (h : lo < hi) :
    mpz_raw_range base lo hi |-- mpz_raw_header base lo ** mpz_raw_range base (lo+1) hi := by
  unfold mpz_raw_range
  rw [show (hi-lo).toNat = (hi-(lo+1)).toNat+1 from by omega]
  exact fun _ hs => hs

theorem raw_done (base i : Int) : mpz_raw_range base i i |-- emp := by
  unfold mpz_raw_range
  simp only [Int.sub_self, Int.toNat_zero]
  exact fun _ hs => hs.2

theorem initialized_snoc (base lo hi : Int) (xs : List Int) (v : Int) :
    store_array_rec mpz_store base lo hi xs ** mpz_store base hi v |--
      store_array_rec mpz_store base lo (hi+1) (xs ++ [v]) := by
  induction xs generalizing lo with
  | nil =>
    change ((“lo = hi” && (“([] : List Int) = []” && emp)) ** mpz_store base hi v) |--
      mpz_store base lo v ** (“lo+1=hi+1” && (“([] : List Int) = []” && emp))
    pureIntros
    subst_vars
    entailer!
  | cons x xs ih =>
    change (mpz_store base lo x ** store_array_rec mpz_store base (lo+1) hi xs) ** mpz_store base hi v |--
      mpz_store base lo x ** store_array_rec mpz_store base (lo+1) (hi+1) (xs++[v])
    have ha : (mpz_store base lo x ** store_array_rec mpz_store base (lo+1) hi xs) ** mpz_store base hi v |--
        mpz_store base lo x ** (store_array_rec mpz_store base (lo+1) hi xs ** mpz_store base hi v) := by cancel
    exact naive_C_Rules.toContext.derivable1_trans _ _ _ ha
      (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ (fun _ h=>h) (ih (lo+1)))

theorem array_snoc (base i : Int) (xs : List Int) (v : Int) :
    mpz_array base i xs ** store_Z (base+i*sizeof(struct "__mpz_struct")) v |--
      mpz_array base (i+1) (xs++[v]) := initialized_snoc base 0 i xs v

end SimpleC.EE.test_code_verify.gmp_array_model
