import SimpleC.SL.StoreAux
import SimpleC.SL.CommonAssertion.IntegerStore

namespace SimpleC.SL.StoreAux.StoreLibSig

open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.Mem

-- store_bytes_as is shared with the generalized mainline byte-store library.
theorem uchar_bytes_to_raw (Arch : CArchSig) (Endian : CEndianSig) (R : SeparationLogicSig)
    (p : addr) (n : Nat) (bytes : Vector Int n) :
    R.derivable1 (store_bytes_as R (store_uchar Arch Endian R) p n bytes)
      (store_bytes R p n bytes) := by
  apply store_bytes_as_backward
  intro x z state hs
  exact ((unsigned_byte_store_equiv Arch Endian R x z).2 state hs).2

theorem uchar_bytes_valid_range (Arch : CArchSig) (Endian : CEndianSig) (R : SeparationLogicSig)
    (p : addr) (n : Nat) (bytes : Vector Int n) (hn : 0 < n) :
    R.derivable1 (store_bytes_as R (store_uchar Arch Endian R) p n bytes)
      (R.coq_prop (Arch.valid_addr_range p (n : Int))) := by
  intro state hs
  have hr := store_bytes_as_bounds Arch R (store_uchar Arch Endian R) n p bytes hn
    (fun _ _ _ h => h.1.1) state hs
  exact ⟨hr.1, Int.natCast_nonneg n, hr.2⟩

end SimpleC.SL.StoreAux.StoreLibSig
