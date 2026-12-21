import SimpleC.SL.ArrayLib

-- Byte-chunk and alignment bridges corresponding to Coq ArrayLib.v.
-- The array proofs use public full split/merge facts, not cell/fold unfolding.
namespace SimpleC.SL.ArrayLib.ArrayLibSig

open AUXLib
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CArch
open SimpleC.SL.Mem
open SimpleC.SL.StoreAux
open Unifysl.LogicGenerator.demo932

variable (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
variable (DePredSig : DerivedPredSig Arch Endian CRules)
variable (SLibSig : StoreLibSig Arch Endian CRules DePredSig)

local notation "UBytes" => UCharArray Arch Endian CRules DePredSig SLibSig

noncomputable def union_uchar_chunks (p : addr) : List Int -> CRules.expr
  | [] => CRules.emp
  | n :: sizes =>
      CRules.sepcon ((UBytes).undef_full p n) (union_uchar_chunks (p + n) sizes)

def union_uchar_chunks_size : List Int -> Int
  | [] => 0
  | n :: sizes => n + union_uchar_chunks_size sizes

theorem union_uchar_chunks_size_nonnegative (sizes : List Int)
    (hsizes : Forall (fun n => 0 <= n) sizes) :
    0 <= union_uchar_chunks_size sizes := by
  induction hsizes with
  | nil => exact Int.le_refl 0
  | cons hn _ ih =>
      simp only [union_uchar_chunks_size]
      exact Int.add_nonneg hn ih

theorem union_uchar_chunks_to_full (p : addr) (sizes : List Int)
    (hsizes : Forall (fun n => 0 <= n) sizes) :
    CRules.derivable1
      (union_uchar_chunks Arch Endian CRules DePredSig SLibSig p sizes)
      ((UBytes).undef_full p (union_uchar_chunks_size sizes)) := by
  induction hsizes generalizing p with
  | nil =>
      exact ((UBytes).undef_full_empty p).right
  | @cons n sizes hn hsizes ih =>
      have htail := union_uchar_chunks_size_nonnegative sizes hsizes
      have hsize : (UBytes).sizeA = 1 := rfl
      have hmerge := (UBytes).undef_full_merge_to_undef_full
        p n (n + union_uchar_chunks_size sizes) (by omega)
      have hmerge' : CRules.derivable1
          (CRules.sepcon ((UBytes).undef_full p n)
            ((UBytes).undef_full (p + n) (union_uchar_chunks_size sizes)))
          ((UBytes).undef_full p (n + union_uchar_chunks_size sizes)) := by
        simpa only [hsize, Int.mul_one,
          show n + union_uchar_chunks_size sizes - n = union_uchar_chunks_size sizes by omega]
          using hmerge
      exact CRules.toContext.derivable1_trans _ _ _
        (CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (CRules.toContext.derivable1_refl _) (ih (p + n)))
        hmerge'

theorem union_uchar_full_to_chunks (p : addr) (sizes : List Int)
    (hsizes : Forall (fun n => 0 <= n) sizes) :
    CRules.derivable1
      ((UBytes).undef_full p (union_uchar_chunks_size sizes))
      (union_uchar_chunks Arch Endian CRules DePredSig SLibSig p sizes) := by
  induction hsizes generalizing p with
  | nil =>
      exact ((UBytes).undef_full_empty p).left
  | @cons n sizes hn hsizes ih =>
      have htail := union_uchar_chunks_size_nonnegative sizes hsizes
      have hsize : (UBytes).sizeA = 1 := rfl
      have hsplit := (UBytes).undef_full_split_to_undef_full
        p n (n + union_uchar_chunks_size sizes) (by omega)
      have hsplit' : CRules.derivable1
          ((UBytes).undef_full p (n + union_uchar_chunks_size sizes))
          (CRules.sepcon ((UBytes).undef_full p n)
            ((UBytes).undef_full (p + n) (union_uchar_chunks_size sizes))) := by
        simpa only [hsize, Int.mul_one,
          show n + union_uchar_chunks_size sizes - n = union_uchar_chunks_size sizes by omega]
          using hsplit
      exact CRules.toContext.derivable1_trans _ _ _ hsplit'
        (CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (CRules.toContext.derivable1_refl _) (ih (p + n)))

theorem union_aligned_weaken (whole part p : Int)
    (_hwhole : 0 < whole) (_hpart : 0 < part)
    (hdiv : Z.modulo whole part = 0)
    (hp : Arch.aligned whole p) : Arch.aligned part p := by
  unfold CArchSig.aligned Z.modulo at hp ⊢
  unfold Z.modulo at hdiv
  exact Int.fmod_eq_zero_of_dvd
    (Int.dvd_trans (Int.dvd_of_fmod_eq_zero hdiv) (Int.dvd_of_fmod_eq_zero hp))

theorem union_aligned_add_stride (a p stride : Int)
    (_ha : 0 < a) (hp : Arch.aligned a p)
    (hstride : Z.modulo stride a = 0) : Arch.aligned a (p + stride) := by
  unfold CArchSig.aligned Z.modulo at hp ⊢
  unfold Z.modulo at hstride
  exact Int.fmod_eq_zero_of_dvd
    (Int.dvd_add (Int.dvd_of_fmod_eq_zero hp) (Int.dvd_of_fmod_eq_zero hstride))

-- The undefined Char/UChar/Bool representations are the same valid byte.
-- These bridges do not assert equivalence of their initialized value stores.
theorem union_undef_char_to_uchar_full (p : addr) :
    CRules.derivable1 (undef_store_char Arch CRules p)
      ((UBytes).undef_full p 1) := by
  have hzero : CRules.derivable1 (undef_store_char Arch CRules p)
      ((UBytes).undef_at p 0) := ((UBytes).undef_at_zero p).right
  exact CRules.toContext.derivable1_trans _ _ _ hzero
    ((UBytes).undef_seg_single p 0)

theorem union_uchar_full_to_undef_char (p : addr) :
    CRules.derivable1 ((UBytes).undef_full p 1)
      (undef_store_char Arch CRules p) := by
  have hzero : CRules.derivable1 ((UBytes).elementCell.undef_cell p)
      (undef_store_char Arch CRules p) := CRules.toContext.derivable1_refl _
  have hunfold := ((UBytes).undef_full_unfold p 0 [] (by omega)).left
  have hcells := CRules.toContext.derivable1_sepcon_mono _ _ _ _
    hzero ((UBytes).undef_seg_empty p 1).left
  exact CRules.toContext.derivable1_trans _ _ _ hunfold
    (CRules.toContext.derivable1_trans _ _ _ hcells
      (CRules.toContext.derivable1_sepcon_emp_l _))

theorem union_undef_uchar_to_uchar_full (p : addr) :
    CRules.derivable1 (undef_store_uchar Arch CRules p)
      ((UBytes).undef_full p 1) :=
  union_undef_char_to_uchar_full Arch Endian CRules DePredSig SLibSig p

theorem union_uchar_full_to_undef_uchar (p : addr) :
    CRules.derivable1 ((UBytes).undef_full p 1)
      (undef_store_uchar Arch CRules p) :=
  union_uchar_full_to_undef_char Arch Endian CRules DePredSig SLibSig p

theorem union_undef_bool_to_uchar_full (p : addr) :
    CRules.derivable1 (undef_store_bool Arch CRules p)
      ((UBytes).undef_full p 1) := by
  intro state hs
  apply union_undef_char_to_uchar_full Arch Endian CRules DePredSig SLibSig p state
  exact ⟨hs.1, CRules.toContext.derivable1_sepcon_emp_r _ state hs.2⟩

theorem union_uchar_full_to_undef_bool (p : addr) :
    CRules.derivable1 ((UBytes).undef_full p 1)
      (undef_store_bool Arch CRules p) := by
  intro state hs
  have hc := union_uchar_full_to_undef_char Arch Endian CRules DePredSig SLibSig p state hs
  exact ⟨hc.1, CRules.toContext.derivable1_sepcon_emp_l _ state hc.2⟩

end SimpleC.SL.ArrayLib.ArrayLibSig

namespace SimpleC.SL.ArrayLib

export ArrayLibSig
  (union_uchar_chunks union_uchar_chunks_size
    union_uchar_chunks_size_nonnegative union_uchar_chunks_to_full
    union_uchar_full_to_chunks union_aligned_weaken union_aligned_add_stride
    union_undef_char_to_uchar_full union_uchar_full_to_undef_char
    union_undef_uchar_to_uchar_full union_uchar_full_to_undef_uchar
    union_undef_bool_to_uchar_full union_uchar_full_to_undef_bool)

end SimpleC.SL.ArrayLib
