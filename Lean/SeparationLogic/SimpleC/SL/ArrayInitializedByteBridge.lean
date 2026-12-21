import SimpleC.SL.ArrayByteBridge
import SimpleC.SL.StoreAux.InitializedBytes

namespace SimpleC.SL.ArrayLib.ArrayLibSig

open AUXLib
open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
open SimpleC.SL.StoreAux
open SimpleC.SL.StoreAux.StoreLibSig

variable (Arch : CArchSig) (Endian : CEndianSig) (R : SeparationLogicSig)
variable (D : DerivedPredSig Arch Endian R) (S : StoreLibSig Arch Endian R D)

local notation "UBytes" => UCharArray Arch Endian R D S

private theorem vector_list_cons (n : Nat) (bytes : Vector Int (n + 1)) :
    bytes.toList = SimpleC.SL.CArch.vector_head bytes :: (SimpleC.SL.CArch.vector_tail bytes).toList := by
  conv_lhs => rw [← SimpleC.SL.CArch.vector_cons_eta bytes]
  simp [SimpleC.SL.CArch.vector_cons, Vector.toList_cast, Vector.toList_append]

theorem uchar_indexed_seg_bytes (n : Nat) (bytes : Vector Int n) (x lo : Int) :
    R.logic_equiv
      (indexed_seg R ((UBytes).at_ x) lo (lo + (n : Int)) bytes.toList)
      (store_bytes_as R (store_uchar Arch Endian R) (x + lo) n bytes) := by
  induction n generalizing lo with
  | zero =>
      have hb : bytes.toList = [] := Vector.toList_eq_nil_iff.mpr rfl
      simp only [hb, Int.natCast_zero, Int.add_zero, indexed_seg, store_bytes_as]
      constructor
      · intro _ hs; exact hs.2
      · intro _ hs; exact ⟨True.intro, hs⟩
  | succ n ih =>
      rw [vector_list_cons]
      have heq : lo + ((n + 1 : Nat) : Int) = lo + 1 + (n : Int) := by omega
      have haddr : x + (lo + 1) = x + lo + 1 := by omega
      simp only [heq, indexed_seg, store_bytes_as]
      have hhead : (UBytes).at_ x lo (SimpleC.SL.CArch.vector_head bytes) =
          store_uchar Arch Endian R (x + lo) (SimpleC.SL.CArch.vector_head bytes) := by
        change store_uchar Arch Endian R (x + lo * 1) _ = _
        rw [Int.mul_one]
      rw [hhead]
      have ht := ih (SimpleC.SL.CArch.vector_tail bytes) (lo + 1)
      rw [haddr] at ht
      constructor
      · exact R.toContext.derivable1_sepcon_mono _ _ _ _
          (R.toContext.derivable1_refl _) ht.1
      · exact R.toContext.derivable1_sepcon_mono _ _ _ _
          (R.toContext.derivable1_refl _) ht.2

theorem uchar_full_bytes (n : Nat) (p : Int) (bytes : Vector Int n) :
    R.logic_equiv ((UBytes).full p (n : Int) bytes.toList)
      (store_bytes_as R (store_uchar Arch Endian R) p n bytes) := by
  simpa only [Int.add_zero, Int.zero_add] using
    uchar_indexed_seg_bytes Arch Endian R D S n bytes p 0

theorem uchar_full_to_store_integer (n : Nat) (align p : Int)
    (bytes : Vector Int n) (v : Int) (hn : 0 < n)
    (ha : Arch.aligned align p) (hm : Endian.merge_n_bytes n bytes v)
    (hv : valid_signed_value n v) :
    R.derivable1 ((UBytes).full p (n : Int) bytes.toList)
      (store_integer Arch Endian R n align p v) := by
  intro state hs
  have hb := (uchar_full_bytes Arch Endian R D S n p bytes).1 state hs
  have hr := uchar_bytes_valid_range Arch Endian R p n bytes hn state hb
  exact ⟨⟨⟨hr, ha⟩, hv⟩, bytes, hm, uchar_bytes_to_raw Arch Endian R p n bytes state hb⟩

theorem uchar_full_to_store_uinteger (n : Nat) (align p : Int)
    (bytes : Vector Int n) (v : Int) (hn : 0 < n)
    (ha : Arch.aligned align p) (hm : Endian.merge_n_bytes n bytes v)
    (hv : valid_unsigned_value n v) :
    R.derivable1 ((UBytes).full p (n : Int) bytes.toList)
      (store_uinteger Arch Endian R n align p v) := by
  intro state hs
  have hb := (uchar_full_bytes Arch Endian R D S n p bytes).1 state hs
  have hr := uchar_bytes_valid_range Arch Endian R p n bytes hn state hb
  exact ⟨⟨⟨hr, ha⟩, hv⟩, bytes, hm, uchar_bytes_to_raw Arch Endian R p n bytes state hb⟩

end SimpleC.SL.ArrayLib.ArrayLibSig
