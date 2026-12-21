import SimpleC.SL.ArrayByteBridge

namespace SimpleC.SL.ArrayLib.ArrayLibSig.ArrayUndefByteBridge

open AUXLib
open SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CArch
open SimpleC.SL.Mem
open SimpleC.SL.StoreAux
open Unifysl.LogicGenerator.demo932

variable (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
variable (DePredSig : DerivedPredSig Arch Endian CRules)
variable (SLibSig : StoreLibSig Arch Endian CRules DePredSig)
variable (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)

local notation "EArray" => (ArrayFacade.mk EC : ArrayFacade Arch Endian CRules DePredSig SLibSig)
local notation "UBytes" => UCharArray Arch Endian CRules DePredSig SLibSig

theorem undef_full_one (p : addr) :
    CRules.logic_equiv ((EArray).undef_full p 1) (EC.undef_cell p) := by
  constructor
  · have hunfold := ((EArray).undef_full_unfold p 0 [] (by omega)).left
    have hcells := CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (CRules.toContext.derivable1_refl (EC.undef_cell p))
      ((EArray).undef_seg_empty p 1).left
    exact CRules.toContext.derivable1_trans _ _ _ hunfold
      (CRules.toContext.derivable1_trans _ _ _ hcells
        (CRules.toContext.derivable1_sepcon_emp_l _))
  · exact CRules.toContext.derivable1_trans _ _ _
      ((EArray).undef_at_zero p).right ((EArray).undef_seg_single p 0)

theorem undef_full_nat_to_uchar_full
    (Helem : ∀ p, CRules.derivable1 (EC.undef_cell p)
      ((UBytes).undef_full p EC.sizeA)) (p : addr) (n : Nat) :
    CRules.derivable1 ((EArray).undef_full p (n : Int))
      ((UBytes).undef_full p ((n : Int) * EC.sizeA)) := by
  induction n generalizing p with
  | zero =>
      simpa only [Int.natCast_zero, Int.zero_mul] using CRules.toContext.derivable1_trans _ _ _
        ((EArray).undef_full_empty p).left ((UBytes).undef_full_empty p).right
  | succ n ih =>
      by_cases hsize : 0 ≤ EC.sizeA
      ·
        have hn0 : 0 ≤ (n : Int) := Int.natCast_nonneg n
        have htail : 0 ≤ (n : Int) * EC.sizeA := Int.mul_nonneg hn0 hsize
        have hnat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.natCast_add_one n
        have hlen : ((n : Int) + 1) * EC.sizeA = EC.sizeA + (n : Int) * EC.sizeA := by ring
        have hsplit : CRules.derivable1 ((EArray).undef_full p ((n : Int) + 1))
            (CRules.sepcon ((EArray).undef_full p 1)
              ((EArray).undef_full (p + EC.sizeA) (n : Int))) := by
          simpa only [Int.one_mul, show (n : Int) + 1 - 1 = (n : Int) by omega] using
            (EArray).undef_full_split_to_undef_full p 1 ((n : Int) + 1) (by omega)
        have hhead := CRules.toContext.derivable1_trans _ _ _
          (undef_full_one Arch Endian CRules DePredSig SLibSig EC p).left (Helem p)
        have hmerge : CRules.derivable1
            (CRules.sepcon ((UBytes).undef_full p EC.sizeA)
              ((UBytes).undef_full (p + EC.sizeA) ((n : Int) * EC.sizeA)))
            ((UBytes).undef_full p (EC.sizeA + (n : Int) * EC.sizeA)) := by
          simpa only [show (UBytes).sizeA = 1 from rfl, Int.mul_one,
            show EC.sizeA + (n : Int) * EC.sizeA - EC.sizeA = (n : Int) * EC.sizeA by omega] using
            (UBytes).undef_full_merge_to_undef_full p EC.sizeA
              (EC.sizeA + (n : Int) * EC.sizeA) (by omega)
        have hresult := CRules.toContext.derivable1_trans _ _ _ hsplit
          (CRules.toContext.derivable1_trans _ _ _
            (CRules.toContext.derivable1_sepcon_mono _ _ _ _ hhead (ih (p + EC.sizeA))) hmerge)
        simpa only [hnat, hlen] using hresult
      · intro state hs
        have hr := (EArray).undef_full_length_range p ((n + 1 : Nat) : Int) state hs
        have hp : 0 < ((n + 1 : Nat) : Int) := by omega
        have hn := hr.1
        change 0 ≤ ((n + 1 : Nat) : Int) * EC.sizeA at hn
        have hnegative := Int.mul_neg_of_pos_of_neg hp (by omega : EC.sizeA < 0)
        omega

theorem uchar_full_to_undef_full_nat (alignA : Int)
    (Halign : 0 < alignA) (Hstride : Z.modulo EC.sizeA alignA = 0)
    (Helem : ∀ p, Arch.aligned alignA p →
      CRules.derivable1 ((UBytes).undef_full p EC.sizeA) (EC.undef_cell p))
    (p : addr) (n : Nat) (Hp : Arch.aligned alignA p) :
    CRules.derivable1 ((UBytes).undef_full p ((n : Int) * EC.sizeA))
      ((EArray).undef_full p (n : Int)) := by
  induction n generalizing p with
  | zero =>
      simpa only [Int.natCast_zero, Int.zero_mul] using CRules.toContext.derivable1_trans _ _ _
        ((UBytes).undef_full_empty p).left ((EArray).undef_full_empty p).right
  | succ n ih =>
      by_cases hsize : 0 ≤ EC.sizeA
      ·
        have hn0 : 0 ≤ (n : Int) := Int.natCast_nonneg n
        have htail : 0 ≤ (n : Int) * EC.sizeA := Int.mul_nonneg hn0 hsize
        have hnat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.natCast_add_one n
        have hlen : ((n : Int) + 1) * EC.sizeA = EC.sizeA + (n : Int) * EC.sizeA := by ring
        have hsplit : CRules.derivable1
            ((UBytes).undef_full p (EC.sizeA + (n : Int) * EC.sizeA))
            (CRules.sepcon ((UBytes).undef_full p EC.sizeA)
              ((UBytes).undef_full (p + EC.sizeA) ((n : Int) * EC.sizeA))) := by
          simpa only [show (UBytes).sizeA = 1 from rfl, Int.mul_one,
            show EC.sizeA + (n : Int) * EC.sizeA - EC.sizeA = (n : Int) * EC.sizeA by omega] using
            (UBytes).undef_full_split_to_undef_full p EC.sizeA
              (EC.sizeA + (n : Int) * EC.sizeA) (by omega)
        have hhead := CRules.toContext.derivable1_trans _ _ _ (Helem p Hp)
          (undef_full_one Arch Endian CRules DePredSig SLibSig EC p).right
        have hnext : Arch.aligned alignA (p + EC.sizeA) :=
          union_aligned_add_stride Arch alignA p EC.sizeA Halign Hp Hstride
        have hmerge : CRules.derivable1
            (CRules.sepcon ((EArray).undef_full p 1)
              ((EArray).undef_full (p + EC.sizeA) (n : Int)))
            ((EArray).undef_full p ((n : Int) + 1)) := by
          simpa only [Int.one_mul, show (n : Int) + 1 - 1 = (n : Int) by omega] using
            (EArray).undef_full_merge_to_undef_full p 1 ((n : Int) + 1) (by omega)
        have hresult := CRules.toContext.derivable1_trans _ _ _ hsplit
          (CRules.toContext.derivable1_trans _ _ _
            (CRules.toContext.derivable1_sepcon_mono _ _ _ _ hhead
              (ih (p + EC.sizeA) hnext)) hmerge)
        simpa only [hnat, hlen] using hresult
      · intro state hs
        have hr := (UBytes).undef_full_length_range p (((n + 1 : Nat) : Int) * EC.sizeA) state hs
        have hp : 0 < ((n + 1 : Nat) : Int) := by omega
        have hn := hr.1
        change 0 ≤ (((n + 1 : Nat) : Int) * EC.sizeA) * 1 at hn
        have hnegative := Int.mul_neg_of_pos_of_neg hp (by omega : EC.sizeA < 0)
        omega

theorem undef_full_to_uchar_full
    (Helem : ∀ p, CRules.derivable1 (EC.undef_cell p)
      ((UBytes).undef_full p EC.sizeA)) (p : addr) (n : Int) (Hn : 0 ≤ n) :
    CRules.derivable1 ((EArray).undef_full p n)
      ((UBytes).undef_full p (n * EC.sizeA)) := by
  have hn : (n.toNat : Int) = n := Int.toNat_of_nonneg Hn
  simpa only [hn] using
    undef_full_nat_to_uchar_full Arch Endian CRules DePredSig SLibSig EC Helem p n.toNat

theorem uchar_full_to_undef_full (alignA : Int)
    (Halign : 0 < alignA) (Hstride : Z.modulo EC.sizeA alignA = 0)
    (Helem : ∀ p, Arch.aligned alignA p →
      CRules.derivable1 ((UBytes).undef_full p EC.sizeA) (EC.undef_cell p))
    (p : addr) (n : Int) (Hn : 0 ≤ n) (Hp : Arch.aligned alignA p) :
    CRules.derivable1 ((UBytes).undef_full p (n * EC.sizeA))
      ((EArray).undef_full p n) := by
  have hn : (n.toNat : Int) = n := Int.toNat_of_nonneg Hn
  simpa only [hn] using uchar_full_to_undef_full_nat
    Arch Endian CRules DePredSig SLibSig EC alignA Halign Hstride Helem p n.toNat Hp

end SimpleC.SL.ArrayLib.ArrayLibSig.ArrayUndefByteBridge

namespace SimpleC.SL.ArrayLib.ArrayLibSig.ArrayFacade

open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CArch
open SimpleC.SL.Mem
open SimpleC.SL.StoreAux

variable {Arch : CArchSig} {Endian : CEndianSig} {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSig Arch Endian CRules}
variable {SLibSig : StoreLibSig Arch Endian CRules DePredSig}

abbrev undef_full_one (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  ArrayUndefByteBridge.undef_full_one Arch Endian CRules DePredSig SLibSig self.elementCell

abbrev undef_full_nat_to_uchar_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  ArrayUndefByteBridge.undef_full_nat_to_uchar_full
    Arch Endian CRules DePredSig SLibSig self.elementCell

abbrev uchar_full_to_undef_full_nat (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  ArrayUndefByteBridge.uchar_full_to_undef_full_nat
    Arch Endian CRules DePredSig SLibSig self.elementCell

abbrev undef_full_to_uchar_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  ArrayUndefByteBridge.undef_full_to_uchar_full
    Arch Endian CRules DePredSig SLibSig self.elementCell

abbrev uchar_full_to_undef_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  ArrayUndefByteBridge.uchar_full_to_undef_full
    Arch Endian CRules DePredSig SLibSig self.elementCell

end SimpleC.SL.ArrayLib.ArrayLibSig.ArrayFacade
