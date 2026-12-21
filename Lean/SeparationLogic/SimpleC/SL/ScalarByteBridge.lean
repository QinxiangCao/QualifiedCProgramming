import SimpleC.SL.ArrayByteBridge

namespace SimpleC.SL.ArrayLib.ArrayLibSig

open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CArch
open SimpleC.SL.Mem
open SimpleC.SL.StoreAux
open Unifysl.LogicGenerator.demo932

variable (Arch : CArchSig) (Endian : CEndianSig) (R : SeparationLogicSig)
variable (D : DerivedPredSig Arch Endian R) (S : StoreLibSig Arch Endian R D)

local notation "UBytes" => UCharArray Arch Endian R D S

-- Internal normalization only. Public scalar bridges retain the existing
-- scalar stores and the public UCharArray interface.
private theorem scalar_sepcon_emp_eq (P : R.expr) : R.sepcon P R.emp = P := by
  funext state
  apply propext
  exact ⟨R.toContext.derivable1_sepcon_emp_l P state,
    R.toContext.derivable1_sepcon_emp_r P state⟩

private theorem scalar_raw_two (p : Int) :
    store_2byte_noninit R p = store_bytes_noninit R p 2 := by
  simp [store_2byte_noninit, store_bytes_noninit, scalar_sepcon_emp_eq]

private theorem scalar_raw_four (p : Int) :
    store_4byte_noninit R p = store_bytes_noninit R p 4 := by
  simp [store_4byte_noninit, store_bytes_noninit, scalar_sepcon_emp_eq, Int.add_assoc]

private theorem scalar_raw_eight (p : Int) :
    store_8byte_noninit R p = store_bytes_noninit R p 8 := by
  simp [store_8byte_noninit, store_bytes_noninit, scalar_sepcon_emp_eq, Int.add_assoc]

private def scalar_valid_bytes (p : Int) : Nat → R.expr
  | 0 => R.emp
  | n + 1 => R.sepcon (undef_store_uchar Arch R p)
      (scalar_valid_bytes (p + 1) n)

private theorem scalar_full_succ (p : Int) (n : Nat) :
    R.logic_equiv ((UBytes).undef_full p (((n + 1 : Nat) : Int)))
      (R.sepcon ((UBytes).undef_full p 1)
        ((UBytes).undef_full (p + 1) ((n : Int)))) := by
  have hsize : (UBytes).sizeA = 1 := rfl
  have hsub : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
  constructor
  · have h := (UBytes).undef_full_split_to_undef_full p 1
      (((n + 1 : Nat) : Int)) (by omega)
    simpa only [hsize, Int.one_mul, hsub] using h
  · have h := (UBytes).undef_full_merge_to_undef_full p 1
      (((n + 1 : Nat) : Int)) (by omega)
    simpa only [hsize, Int.one_mul, hsub] using h

private theorem scalar_full_valid_bytes (p : Int) (n : Nat) :
    R.logic_equiv ((UBytes).undef_full p ((n : Int)))
      (scalar_valid_bytes Arch R p n) := by
  induction n generalizing p with
  | zero => exact (UBytes).undef_full_empty p
  | succ n ih =>
    constructor
    · exact R.toContext.derivable1_trans _ _ _
        (scalar_full_succ Arch Endian R D S p n).left
        (R.toContext.derivable1_sepcon_mono _ _ _ _
          (union_uchar_full_to_undef_uchar Arch Endian R D S p)
          (ih (p + 1)).left)
    · exact R.toContext.derivable1_trans _ _ _
        (R.toContext.derivable1_sepcon_mono _ _ _ _
          (union_undef_uchar_to_uchar_full Arch Endian R D S p)
          (ih (p + 1)).right)
        (scalar_full_succ Arch Endian R D S p n).right

private theorem scalar_raw_to_valid (p : Int) (n : Nat)
    (hv : ∀ i : Nat, i < n → isvalidptr_char Arch (p + (i : Int))) :
    R.derivable1 (store_bytes_noninit R p n) (scalar_valid_bytes Arch R p n) := by
  induction n generalizing p with
  | zero => exact R.toContext.derivable1_refl _
  | succ n ih =>
    have hhead : R.derivable1 (store_byte_noninit R p)
        (undef_store_uchar Arch R p) := by
      intro state hs
      have hp := hv 0 (by omega)
      change 0 ≤ p + 0 ∧ p + 0 ≤ Arch.addr_max_unsigned at hp
      refine ⟨⟨⟨by omega, by decide, ?_⟩, by simp [CArchSig.aligned, Z.modulo]⟩, ?_⟩
      · change p + 1 - 1 ≤ Arch.addr_max_unsigned
        omega
      exact R.toContext.derivable1_sepcon_emp_r _ state hs
    have htail : ∀ i : Nat, i < n →
        isvalidptr_char Arch (p + 1 + (i : Int)) := by
      intro i hi
      have heq : p + ((i + 1 : Nat) : Int) = p + 1 + (i : Int) := by omega
      simpa only [heq] using hv (i + 1) (by omega)
    exact R.toContext.derivable1_sepcon_mono _ _ _ _ hhead (ih (p + 1) htail)

private theorem scalar_valid_to_raw (p : Int) (n : Nat) :
    R.derivable1 (scalar_valid_bytes Arch R p n) (store_bytes_noninit R p n) := by
  induction n generalizing p with
  | zero => exact R.toContext.derivable1_refl _
  | succ n ih =>
    have hhead : R.derivable1 (undef_store_uchar Arch R p)
        (store_byte_noninit R p) := by
      intro state hs
      exact R.toContext.derivable1_sepcon_emp_l _ state hs.2
    exact R.toContext.derivable1_sepcon_mono _ _ _ _ hhead (ih (p + 1))

private theorem scalar_valid_at (p : Int) (n i : Nat) (hi : i < n) :
    R.derivable1 (scalar_valid_bytes Arch R p n)
      (R.coq_prop (isvalidptr_char Arch (p + (i : Int)))) := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    intro state hs
    rcases hs with ⟨leftState, rightState, _, hhead, htail⟩
    cases i with
    | zero =>
      change 0 ≤ p + (0 : Nat) ∧ p + (0 : Nat) ≤ Arch.addr_max_unsigned
      rcases hhead.1.1 with ⟨hstart, _, hend⟩
      change p + 1 - 1 ≤ Arch.addr_max_unsigned at hend
      constructor <;> omega
    | succ i =>
      have heq : p + ((i + 1 : Nat) : Int) = p + 1 + (i : Int) := by omega
      simpa only [heq] using ih (p + 1) i (by omega) rightState htail

private theorem scalar_bytes_to_full (p : Int) (n : Nat)
    (hrange : 0 ≤ p ∧ p + (n : Int) - 1 ≤ Arch.addr_max_unsigned) :
    R.derivable1 (store_bytes_noninit R p n)
      ((UBytes).undef_full p ((n : Int))) := by
  have hv : ∀ i : Nat, i < n → isvalidptr_char Arch (p + (i : Int)) := by
    intro i hi
    change 0 ≤ p + (i : Int) ∧ p + (i : Int) ≤ Arch.addr_max_unsigned
    constructor <;> omega
  exact R.toContext.derivable1_trans _ _ _
    (scalar_raw_to_valid Arch R p n hv)
    (scalar_full_valid_bytes Arch Endian R D S p n).right

private theorem scalar_full_to_bytes (p : Int) (n : Nat) (hn : 0 < n) :
    R.derivable1 ((UBytes).undef_full p ((n : Int)))
      (R.andp (R.coq_prop
        (0 ≤ p ∧ p + (n : Int) - 1 ≤ Arch.addr_max_unsigned))
        (store_bytes_noninit R p n)) := by
  intro state hs
  have hchain := (scalar_full_valid_bytes Arch Endian R D S p n).left state hs
  have hfirst := scalar_valid_at Arch R p n 0 hn state hchain
  have hlast := scalar_valid_at Arch R p n (n - 1) (by omega) state hchain
  have hstart : 0 ≤ p := by simpa using hfirst.1
  have hend : p + (n : Int) - 1 ≤ Arch.addr_max_unsigned := by
    have hlastBound := hlast.2
    change p + ((n - 1 : Nat) : Int) ≤ Arch.addr_max_unsigned at hlastBound
    omega
  exact ⟨⟨hstart, hend⟩, scalar_valid_to_raw Arch R p n state hchain⟩

private theorem scalar_indexed_valid_bytes (n : Nat) (x lo : Int) :
    R.logic_equiv
      (indexed_undef_seg R ((UBytes).undef_at x) lo (lo + (n : Int)) n)
      (scalar_valid_bytes Arch R (x + lo) n) := by
  induction n generalizing lo with
  | zero =>
    constructor
    · intro _ h; exact h.2
    · intro _ h; exact ⟨by change lo = lo + (0 : Int); omega, h⟩
  | succ n ih =>
    have heq : lo + ((n + 1 : Nat) : Int) = (lo + 1) + (n : Int) := by omega
    have haddr : x + (lo + 1) = x + lo + 1 := by omega
    have hhead : (UBytes).undef_at x lo = undef_store_uchar Arch R (x + lo) := by
      change undef_store_uchar Arch R (x + lo * 1) = _
      rw [Int.mul_one]
    simp only [indexed_undef_seg, scalar_valid_bytes, heq, hhead]
    have ht := ih (lo + 1)
    rw [haddr] at ht
    constructor
    · exact R.toContext.derivable1_sepcon_mono _ _ _ _ (R.toContext.derivable1_refl _) ht.1
    · exact R.toContext.derivable1_sepcon_mono _ _ _ _ (R.toContext.derivable1_refl _) ht.2

theorem union_bytes_to_indexed_uchar (n : Nat) (x lo : Int)
    (hrange : Arch.valid_addr_range (x + lo) (Int.ofNat n)) :
    R.derivable1 (undef_store_bytes R (x + lo) n)
      (indexed_undef_seg R ((UBytes).undef_at x) lo (lo + Int.ofNat n) n) := by
  have hv : ∀ i : Nat, i < n → isvalidptr_char Arch (x + lo + (i : Int)) := by
    intro i hi
    change 0 ≤ x + lo + (i : Int) ∧ x + lo + (i : Int) ≤ Arch.addr_max_unsigned
    rcases hrange with ⟨hlo, _, hhi⟩
    change x + lo + (n : Int) - 1 ≤ Arch.addr_max_unsigned at hhi
    constructor <;> omega
  exact R.toContext.derivable1_trans _ _ _
    (scalar_raw_to_valid Arch R (x + lo) n hv)
    (scalar_indexed_valid_bytes Arch Endian R D S n x lo).2

theorem union_indexed_uchar_to_bytes (n : Nat) (x lo : Int) :
    R.derivable1
      (indexed_undef_seg R ((UBytes).undef_at x) lo (lo + Int.ofNat n) n)
      (R.andp (R.coq_prop (n = 0 ∨ Arch.valid_addr_range (x + lo) (Int.ofNat n)))
        (undef_store_bytes R (x + lo) n)) := by
  intro state hs
  have hc := (scalar_indexed_valid_bytes Arch Endian R D S n x lo).1 state hs
  by_cases hn : n = 0
  · exact ⟨Or.inl hn, scalar_valid_to_raw Arch R (x + lo) n state hc⟩
  · have hf := (scalar_full_valid_bytes Arch Endian R D S (x + lo) n).2 state hc
    have hb := scalar_full_to_bytes Arch Endian R D S (x + lo) n (Nat.pos_of_ne_zero hn) state hf
    exact ⟨Or.inr ⟨hb.1.1, Int.natCast_nonneg n, hb.1.2⟩, hb.2⟩

theorem union_undef_integer_to_uchar_full (n : Nat) (align p : Int) :
    R.derivable1 (undef_store_integer Arch R n align p)
      ((UBytes).undef_full p (Int.ofNat n)) := by
  intro state hs
  exact scalar_bytes_to_full Arch Endian R D S p n
    ⟨hs.1.1.1, hs.1.1.2.2⟩ state hs.2

theorem union_uchar_full_to_undef_integer (n : Nat) (align p : Int)
    (hn : 0 < n) (hp : Arch.aligned align p) :
    R.derivable1 ((UBytes).undef_full p (Int.ofNat n))
      (undef_store_integer Arch R n align p) := by
  intro state hs
  have hb := scalar_full_to_bytes Arch Endian R D S p n hn state hs
  exact ⟨⟨⟨hb.1.1, Int.natCast_nonneg n, hb.1.2⟩, hp⟩, hb.2⟩

theorem union_undef_short_to_uchar_full (p : Int) :
    R.derivable1 (undef_store_short Arch R p) ((UBytes).undef_full p 2) := by
  intro state hs
  exact scalar_bytes_to_full Arch Endian R D S p 2
    ⟨hs.1.1.1, hs.1.1.2.2⟩ state hs.2

theorem union_uchar_full_to_undef_short (p : Int) (hp : Arch.aligned 2 p) :
    R.derivable1 ((UBytes).undef_full p 2) (undef_store_short Arch R p) := by
  intro state hs
  have hb := scalar_full_to_bytes Arch Endian R D S p 2 (by decide) state hs
  have ha : Arch.aligned 2 p :=
    Arch.aligned_weaken 2 2 p (by decide) (by decide) (by decide) hp
  exact ⟨⟨⟨hb.1.1, by decide, hb.1.2⟩, ha⟩, hb.2⟩

theorem union_undef_int_to_uchar_full (p : Int) :
    R.derivable1 (undef_store_int Arch R p) ((UBytes).undef_full p 4) := by
  intro state hs
  exact scalar_bytes_to_full Arch Endian R D S p 4
    ⟨hs.1.1.1, hs.1.1.2.2⟩ state hs.2

theorem union_uchar_full_to_undef_int (p : Int) (hp : Arch.aligned 4 p) :
    R.derivable1 ((UBytes).undef_full p 4) (undef_store_int Arch R p) := by
  intro state hs
  have hb := scalar_full_to_bytes Arch Endian R D S p 4 (by decide) state hs
  have ha : Arch.aligned 4 p :=
    Arch.aligned_weaken 4 4 p (by decide) (by decide) (by decide) hp
  exact ⟨⟨⟨hb.1.1, by decide, hb.1.2⟩, ha⟩, hb.2⟩

theorem union_undef_int64_to_uchar_full (p : Int) :
    R.derivable1 (undef_store_int64 Arch R p) ((UBytes).undef_full p 8) := by
  intro state hs
  exact scalar_bytes_to_full Arch Endian R D S p 8
    ⟨hs.1.1.1, hs.1.1.2.2⟩ state hs.2

theorem union_uchar_full_to_undef_int64 (p : Int) (hp : Arch.aligned 8 p) :
    R.derivable1 ((UBytes).undef_full p 8) (undef_store_int64 Arch R p) := by
  intro state hs
  have hb := scalar_full_to_bytes Arch Endian R D S p 8 (by decide) state hs
  have ha : Arch.aligned 4 p :=
    Arch.aligned_weaken 4 8 p (by decide) (by decide) (by decide) hp
  exact ⟨⟨⟨hb.1.1, by decide, hb.1.2⟩, ha⟩, hb.2⟩

theorem union_undef_double_to_uchar_full (p : Int) :
    R.derivable1 (undef_store_double Arch R p) ((UBytes).undef_full p 8) := by
  intro state hs
  exact scalar_bytes_to_full Arch Endian R D S p 8
    ⟨hs.1.1.1, hs.1.1.2.2⟩ state hs.2

theorem union_uchar_full_to_undef_double (p : Int) (hp : Arch.aligned 8 p) :
    R.derivable1 ((UBytes).undef_full p 8) (undef_store_double Arch R p) := by
  intro state hs
  have hb := scalar_full_to_bytes Arch Endian R D S p 8 (by decide) state hs
  have ha : Arch.aligned 8 p :=
    Arch.aligned_weaken 8 8 p (by decide) (by decide) (by decide) hp
  exact ⟨⟨⟨hb.1.1, by decide, hb.1.2⟩, ha⟩, hb.2⟩

theorem union_undef_int128_to_uchar_full (p : Int) :
    R.derivable1 (undef_store_int128 Arch R p) ((UBytes).undef_full p 16) := by
  intro state hs
  exact scalar_bytes_to_full Arch Endian R D S p 16
    ⟨hs.1.1.1, hs.1.1.2.2⟩ state hs.2

theorem union_uchar_full_to_undef_int128 (p : Int) (hp : Arch.aligned 16 p) :
    R.derivable1 ((UBytes).undef_full p 16) (undef_store_int128 Arch R p) := by
  intro state hs
  have hb := scalar_full_to_bytes Arch Endian R D S p 16 (by decide) state hs
  have ha : Arch.aligned 4 p :=
    Arch.aligned_weaken 4 16 p (by decide) (by decide) (by decide) hp
  exact ⟨⟨⟨hb.1.1, by decide, hb.1.2⟩, ha⟩, hb.2⟩

theorem union_undef_long_double_to_uchar_full (p : Int) :
    R.derivable1 (undef_store_long_double Arch R p) ((UBytes).undef_full p 16) := by
  intro state hs
  exact scalar_bytes_to_full Arch Endian R D S p 16
    ⟨hs.1.1.1, hs.1.1.2.2⟩ state hs.2

theorem union_uchar_full_to_undef_long_double (p : Int) (hp : Arch.aligned 16 p) :
    R.derivable1 ((UBytes).undef_full p 16) (undef_store_long_double Arch R p) := by
  intro state hs
  have hb := scalar_full_to_bytes Arch Endian R D S p 16 (by decide) state hs
  have ha : Arch.aligned 8 p :=
    Arch.aligned_weaken 8 16 p (by decide) (by decide) (by decide) hp
  exact ⟨⟨⟨hb.1.1, by decide, hb.1.2⟩, ha⟩, hb.2⟩

theorem union_undef_ushort_to_uchar_full (p : Int) :
    R.derivable1 (undef_store_ushort Arch R p) ((UBytes).undef_full p 2) :=
  union_undef_short_to_uchar_full Arch Endian R D S p

theorem union_uchar_full_to_undef_ushort (p : Int) (hp : Arch.aligned 2 p) :
    R.derivable1 ((UBytes).undef_full p 2) (undef_store_ushort Arch R p) :=
  union_uchar_full_to_undef_short Arch Endian R D S p hp

theorem union_undef_uint_to_uchar_full (p : Int) :
    R.derivable1 (undef_store_uint Arch R p) ((UBytes).undef_full p 4) :=
  union_undef_int_to_uchar_full Arch Endian R D S p

theorem union_uchar_full_to_undef_uint (p : Int) (hp : Arch.aligned 4 p) :
    R.derivable1 ((UBytes).undef_full p 4) (undef_store_uint Arch R p) :=
  union_uchar_full_to_undef_int Arch Endian R D S p hp

theorem union_undef_float_to_uchar_full (p : Int) :
    R.derivable1 (undef_store_float Arch R p) ((UBytes).undef_full p 4) :=
  union_undef_int_to_uchar_full Arch Endian R D S p

theorem union_uchar_full_to_undef_float (p : Int) (hp : Arch.aligned 4 p) :
    R.derivable1 ((UBytes).undef_full p 4) (undef_store_float Arch R p) :=
  union_uchar_full_to_undef_int Arch Endian R D S p hp

theorem union_undef_uint64_to_uchar_full (p : Int) :
    R.derivable1 (undef_store_uint64 Arch R p) ((UBytes).undef_full p 8) :=
  union_undef_int64_to_uchar_full Arch Endian R D S p

theorem union_uchar_full_to_undef_uint64 (p : Int) (hp : Arch.aligned 8 p) :
    R.derivable1 ((UBytes).undef_full p 8) (undef_store_uint64 Arch R p) :=
  union_uchar_full_to_undef_int64 Arch Endian R D S p hp

theorem union_undef_uint128_to_uchar_full (p : Int) :
    R.derivable1 (undef_store_uint128 Arch R p) ((UBytes).undef_full p 16) :=
  union_undef_int128_to_uchar_full Arch Endian R D S p

theorem union_uchar_full_to_undef_uint128 (p : Int) (hp : Arch.aligned 16 p) :
    R.derivable1 ((UBytes).undef_full p 16) (undef_store_uint128 Arch R p) :=
  union_uchar_full_to_undef_int128 Arch Endian R D S p hp



theorem union_undef_ptr_to_uchar_full (p : Int) :
    R.derivable1 (undef_store_ptr Arch R p)
      ((UBytes).undef_full p Arch.ptr_size_Z) := by
  rw [undef_store_ptr_bytes]
  intro state hs
  have hrange : 0 ≤ p ∧ p + (Arch.ptr_size : Int) - 1 ≤ Arch.addr_max_unsigned :=
    ⟨hs.1.1, hs.1.2.1⟩
  have hbytes : store_bytes_noninit R p Arch.ptr_size state := hs.2
  exact scalar_bytes_to_full Arch Endian R D S p Arch.ptr_size hrange state hbytes

theorem union_uchar_full_to_undef_ptr (p : Int) (hp : Arch.aligned Arch.ptr_align p) :
    R.derivable1 ((UBytes).undef_full p Arch.ptr_size_Z)
      (undef_store_ptr Arch R p) := by
  rw [undef_store_ptr_bytes]
  intro state hs
  have hn : 0 < Arch.ptr_size := by
    have h := Arch.ptr_size_pos
    change (0 : Int) < (Arch.ptr_size : Int) at h
    omega
  have hb := scalar_full_to_bytes Arch Endian R D S p Arch.ptr_size hn state hs
  exact ⟨⟨hb.1.1, hb.1.2, hp⟩, hb.2⟩

end SimpleC.SL.ArrayLib.ArrayLibSig
