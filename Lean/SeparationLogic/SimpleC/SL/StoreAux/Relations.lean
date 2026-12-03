import SimpleC.SL.StoreAux.Generic

namespace SimpleC.SL.StoreAux.StoreLibSig

open SimpleC.SL.CNotation
open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.IntLib
open SimpleC.SL.FloatLib
open Unifysl.LogicGenerator.demo932

private theorem false_sepcon_elim (CRules : SeparationLogicSig) (Q : CRules.expr) :
    CRules.derivable1
      (CRules.sepcon (CRules.coq_prop False) Q) (CRules.coq_prop False) := by
  intro state h
  rcases h with ⟨_, _, _, hfalse, _⟩
  exact hfalse

private theorem absorb_false (CRules : SeparationLogicSig)
    (P Q : CRules.expr) (hP : CRules.derivable1 P (CRules.coq_prop False)) :
    CRules.derivable1 (CRules.sepcon P Q) (CRules.coq_prop False) := by
  exact CRules.toContext.derivable1_trans _ _ _
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _ hP
      (CRules.toContext.derivable1_truep_intros Q))
    (false_sepcon_elim CRules CRules.truep)

private theorem dup_sepcon_prefix (CRules : SeparationLogicSig)
    (A Q : CRules.expr)
    (hdup : CRules.derivable1 (CRules.sepcon A A) (CRules.coq_prop False)) :
    CRules.derivable1
      (CRules.sepcon (CRules.sepcon A Q) (CRules.sepcon A Q))
      (CRules.coq_prop False) := by
  have hleft :
      CRules.derivable1 (CRules.sepcon (CRules.sepcon A Q) A)
        (CRules.coq_prop False) := by
    exact CRules.toContext.derivable1_trans _ _ _
      (CRules.toContext.derivable1_sepcon_comm (CRules.sepcon A Q) A)
      (CRules.toContext.derivable1_trans _ _ _
        (CRules.toContext.derivable1_sepcon_assoc1 A A Q)
        (absorb_false CRules (CRules.sepcon A A) Q hdup))
  exact CRules.toContext.derivable1_trans _ _ _
    (CRules.toContext.derivable1_sepcon_assoc1 (CRules.sepcon A Q) A Q)
    (absorb_false CRules (CRules.sepcon (CRules.sepcon A Q) A) Q hleft)

theorem dup_undef_store_byte (CRules : SeparationLogicSig) (x : Int) :
    CRules.derivable1 (CRules.sepcon (undef_store_byte CRules x) (undef_store_byte CRules x))
      (CRules.coq_prop False) := CRules.dup_mstore_noninit x

theorem dup_undef_store_bytes (CRules : SeparationLogicSig) (x : Int) (n : Nat) (hn : 0 < n) :
    CRules.derivable1 (CRules.sepcon (undef_store_bytes CRules x n) (undef_store_bytes CRules x n))
      (CRules.coq_prop False) := by
  cases n with
  | zero => omega
  | succ n => exact dup_sepcon_prefix CRules _ _ (dup_undef_store_byte CRules x)

theorem undef_store_int_exclusive (Arch : CArchSig) (CRules : SeparationLogicSig)
    (n : Nat) (align x : Int) (hn : 0 < n) :
    CRules.derivable1
      (CRules.sepcon (undef_store_integer Arch CRules n align x) (undef_store_integer Arch CRules n align x))
      (CRules.coq_prop False) := by
  intro state ⟨s1, s2, hj, h1, h2⟩
  exact dup_undef_store_bytes CRules x n hn state ⟨s1, s2, hj, h1.2, h2.2⟩

section Canonical

variable {Arch : CArchSig} {Endian : CEndianSig}

local notation "merge_short" => DerivedPredSig.merge_short Endian
local notation "merge_int" => DerivedPredSig.merge_int Endian
local notation "merge_int64" => DerivedPredSig.merge_int64 Endian
local notation "store_2byte" => DerivedPredSig.store_2byte Endian
local notation "store_4byte" => DerivedPredSig.store_4byte Endian
local notation "store_8byte" => DerivedPredSig.store_8byte Endian
local notation "store_16byte" => DerivedPredSig.store_16byte Endian
local notation "store_char" => DerivedPredSig.store_char Arch Endian
local notation "undef_store_char" => DerivedPredSig.undef_store_char Arch
local notation "store_uchar" => DerivedPredSig.store_uchar Arch Endian
local notation "undef_store_uchar" => DerivedPredSig.undef_store_uchar Arch
local notation "store_bool" => DerivedPredSig.store_bool Arch
local notation "undef_store_bool" => DerivedPredSig.undef_store_bool Arch
local notation "store_short" => DerivedPredSig.store_short Arch Endian
local notation "undef_store_short" => DerivedPredSig.undef_store_short Arch
local notation "store_ushort" => DerivedPredSig.store_ushort Arch Endian
local notation "undef_store_ushort" => DerivedPredSig.undef_store_ushort Arch
local notation "store_int" => DerivedPredSig.store_int Arch Endian
local notation "undef_store_int" => DerivedPredSig.undef_store_int Arch
local notation "store_uint" => DerivedPredSig.store_uint Arch Endian
local notation "undef_store_uint" => DerivedPredSig.undef_store_uint Arch
local notation "store_int64" => DerivedPredSig.store_int64 Arch Endian
local notation "undef_store_int64" => DerivedPredSig.undef_store_int64 Arch
local notation "store_uint64" => DerivedPredSig.store_uint64 Arch Endian
local notation "undef_store_uint64" => DerivedPredSig.undef_store_uint64 Arch
local notation "store_int128" => DerivedPredSig.store_int128 Arch Endian
local notation "undef_store_int128" => DerivedPredSig.undef_store_int128 Arch
local notation "store_uint128" => DerivedPredSig.store_uint128 Arch Endian
local notation "undef_store_uint128" => DerivedPredSig.undef_store_uint128 Arch
local notation "store_float" => DerivedPredSig.store_float Arch Endian
local notation "undef_store_float" => DerivedPredSig.undef_store_float Arch
local notation "store_double" => DerivedPredSig.store_double Arch Endian
local notation "undef_store_double" => DerivedPredSig.undef_store_double Arch
local notation "store_long_double" => DerivedPredSig.store_long_double Arch Endian
local notation "undef_store_long_double" => DerivedPredSig.undef_store_long_double Arch
local notation "store_finite_float" => DerivedPredSig.store_finite_float Arch Endian
local notation "undef_store_finite_float" => DerivedPredSig.undef_store_finite_float Arch
local notation "store_finite_double" => DerivedPredSig.store_finite_double Arch Endian
local notation "undef_store_finite_double" => DerivedPredSig.undef_store_finite_double Arch
local notation "store_finite_long_double" =>
  DerivedPredSig.store_finite_long_double Arch Endian
local notation "undef_store_finite_long_double" =>
  DerivedPredSig.undef_store_finite_long_double Arch
local notation "store_ptr" => DerivedPredSig.store_ptr Arch Endian
local notation "undef_store_ptr" => DerivedPredSig.undef_store_ptr Arch
local notation "typed_poly_store" => DerivedPredSig.typed_poly_store Arch Endian
local notation "poly_store" => DerivedPredSig.poly_store Arch Endian
local notation "poly_undef_store" => DerivedPredSig.poly_undef_store Arch
local notation "isvalidptr_char" => DerivedPredSig.isvalidptr_char Arch
local notation "isvalidptr_short" => DerivedPredSig.isvalidptr_short Arch
local notation "isvalidptr_int" => DerivedPredSig.isvalidptr_int Arch
local notation "isvalidptr_int64" => DerivedPredSig.isvalidptr_int64 Arch
local notation "isvalidptr_int128" => DerivedPredSig.isvalidptr_int128 Arch

def merge_int64_by_ints (Endian : CEndianSig) (w1 w2 v : Int) : Prop :=
  ∃ b1 b2 b3 b4 b5 b6 b7 b8,
    DerivedPredSig.merge_int Endian b1 b2 b3 b4 w1 ∧
    DerivedPredSig.merge_int Endian b5 b6 b7 b8 w2 ∧
    DerivedPredSig.merge_int64 Endian b1 b2 b3 b4 b5 b6 b7 b8 v

def signed_int_of_bytes (Endian : CEndianSig) (b1 b2 b3 b4 : Int) : Int :=
  signed_last_nbits
    (DerivedPredSig.n_bytes_to_Z Endian 4 (DerivedPredSig.vec4 b1 b2 b3 b4)) 32

def unsigned_int_of_bytes (Endian : CEndianSig) (b1 b2 b3 b4 : Int) : Int :=
  unsigned_last_nbits
    (DerivedPredSig.n_bytes_to_Z Endian 4 (DerivedPredSig.vec4 b1 b2 b3 b4)) 32

theorem merge_int_signed_of_bytes (b1 b2 b3 b4 : Int) :
    merge_int b1 b2 b3 b4 (signed_int_of_bytes Endian b1 b2 b3 b4) := by
  apply Endian.merge_int_value_eqm b1 b2 b3 b4 _ _
    (signed_Lastnbits_mod_correct _ 32 (by omega))
  exact (Endian.merge_int_equiv_merge_n_bytes b1 b2 b3 b4 _).mpr
    (Endian.merge_n_bytes_self 4 (DerivedPredSig.vec4 b1 b2 b3 b4))

theorem merge_int_unsigned_of_bytes (b1 b2 b3 b4 : Int) :
    merge_int b1 b2 b3 b4 (unsigned_int_of_bytes Endian b1 b2 b3 b4) := by
  apply Endian.merge_int_value_eqm b1 b2 b3 b4 _ _
    (unsigned_Lastnbits_mod_correct _ 32 (by omega))
  exact (Endian.merge_int_equiv_merge_n_bytes b1 b2 b3 b4 _).mpr
    (Endian.merge_n_bytes_self 4 (DerivedPredSig.vec4 b1 b2 b3 b4))

theorem signed_int_of_bytes_range (b1 b2 b3 b4 : Int) :
    Int.min_signed <= signed_int_of_bytes Endian b1 b2 b3 b4 ∧
      signed_int_of_bytes Endian b1 b2 b3 b4 <= Int.max_signed := by
  have h := signed_Lastnbits_range
    (DerivedPredSig.n_bytes_to_Z Endian 4 (DerivedPredSig.vec4 b1 b2 b3 b4)) 32
    (by omega)
  rw [show Z.pow 2 (32 - 1) = 2147483648 by decide] at h
  constructor
  · simpa [signed_int_of_bytes, Int.min_signed, Int.half_modulus,
      Int.modulus] using h.1
  · simpa [signed_int_of_bytes, Int.max_signed, Int.half_modulus,
      Int.modulus] using (show
        signed_last_nbits
          (DerivedPredSig.n_bytes_to_Z Endian 4 (DerivedPredSig.vec4 b1 b2 b3 b4)) 32
            <= 2147483647 by omega)

theorem unsigned_int_of_bytes_range (b1 b2 b3 b4 : Int) :
    0 <= unsigned_int_of_bytes Endian b1 b2 b3 b4 ∧
      unsigned_int_of_bytes Endian b1 b2 b3 b4 <= Int.max_unsigned := by
  have h := unsigned_Lastnbits_range
    (DerivedPredSig.n_bytes_to_Z Endian 4 (DerivedPredSig.vec4 b1 b2 b3 b4)) 32
    (by omega)
  rw [show Z.pow 2 32 = 4294967296 by decide] at h
  exact ⟨by simpa [unsigned_int_of_bytes] using h.1,
    by simpa [unsigned_int_of_bytes, Int.max_unsigned, Int.modulus] using (show
      unsigned_last_nbits
        (DerivedPredSig.n_bytes_to_Z Endian 4 (DerivedPredSig.vec4 b1 b2 b3 b4)) 32
          <= 4294967295 by omega)⟩

theorem valid_object_8_split_4 (x : Int) (h : valid_object Arch x 8 4) :
    valid_object Arch x 4 4 ∧ valid_object Arch (x + 4) 4 4 := by
  obtain ⟨⟨hx, _, hi⟩, ha⟩ := h
  refine ⟨⟨⟨hx, by decide, by omega⟩, ha⟩, ⟨⟨by omega, by decide, by omega⟩, ?_⟩⟩
  change Z.modulo x 4 = 0 at ha
  change Z.modulo (x + 4) 4 = 0
  simp [Z.modulo, Int.add_fmod, show Int.fmod x 4 = 0 from ha]

theorem signed64_object_facts (x v : Int)
    (h : valid_object Arch x 8 4 ∧ valid_signed_value 8 v) :
    (Int64.min_signed ≤ v ∧ v ≤ Int64.max_signed) ∧ aligned_4 x := by
  have hv : -9223372036854775808 ≤ v ∧ v < 9223372036854775808 := h.2
  refine ⟨?_, ?_⟩
  · change -9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807
    omega
  · simpa only [CArchSig.aligned, Z.modulo, aligned_4, Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 4)] using h.1.2

theorem unsigned64_object_facts (x v : Int)
    (h : valid_object Arch x 8 4 ∧ valid_unsigned_value 8 v) :
    (0 ≤ v ∧ v ≤ Int64.max_unsigned) ∧ aligned_4 x := by
  have hv : 0 ≤ v ∧ v < 18446744073709551616 := h.2
  refine ⟨?_, ?_⟩
  · change 0 ≤ v ∧ v ≤ 18446744073709551615
    omega
  · simpa only [CArchSig.aligned, Z.modulo, aligned_4, Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 4)] using h.1.2

theorem store_int64_store_int (CRules : SeparationLogicSig) (p v : Int) :
    CRules.derivable1 (store_int64 CRules p v)
      (CRules.exp Int fun v1 => CRules.exp Int fun v2 =>
        CRules.andp (CRules.coq_prop
          (merge_bytes_split Endian 4 4 v1 v2 v ∧
            (Int64.min_signed <= v ∧ v <= Int64.max_signed) ∧ aligned_4 p))
          (CRules.sepcon (store_int CRules p v1) (store_int CRules (p + 4) v2))) := by
  exact store_number_split Arch Endian CRules 4 4 4 4
    (valid_signed_value 8) (valid_signed_value 4) (valid_signed_value 4)
    (fun x w => (Int64.min_signed ≤ w ∧ w ≤ Int64.max_signed) ∧ aligned_4 x)
    (signed_value_of_bytes Endian) (signed_value_of_bytes Endian)
    (valid_object_8_split_4 (Arch := Arch)) (signed64_object_facts (Arch := Arch))
    (fun bytes => signed_value_of_bytes_spec Endian 4 bytes (by decide))
    (fun bytes => signed_value_of_bytes_spec Endian 4 bytes (by decide)) p v

theorem store_uint64_store_uint (CRules : SeparationLogicSig) (p v : Int) :
    CRules.derivable1 (store_uint64 CRules p v)
      (CRules.exp Int fun v1 => CRules.exp Int fun v2 =>
        CRules.andp (CRules.coq_prop
          (merge_bytes_split Endian 4 4 v1 v2 v ∧
            (0 <= v ∧ v <= Int64.max_unsigned) ∧ aligned_4 p))
          (CRules.sepcon (store_uint CRules p v1) (store_uint CRules (p + 4) v2))) := by
  exact store_number_split Arch Endian CRules 4 4 4 4
    (valid_unsigned_value 8) (valid_unsigned_value 4) (valid_unsigned_value 4)
    (fun x w => (0 ≤ w ∧ w ≤ Int64.max_unsigned) ∧ aligned_4 x)
    (unsigned_value_of_bytes Endian) (unsigned_value_of_bytes Endian)
    (valid_object_8_split_4 (Arch := Arch)) (unsigned64_object_facts (Arch := Arch))
    (fun bytes => unsigned_value_of_bytes_spec Endian 4 bytes (by decide))
    (fun bytes => unsigned_value_of_bytes_spec Endian 4 bytes (by decide)) p v

theorem store_int64_store_uint (CRules : SeparationLogicSig) (p v : Int) :
    CRules.derivable1 (store_int64 CRules p v)
      (CRules.exp Int fun v1 => CRules.exp Int fun v2 =>
        CRules.andp (CRules.coq_prop
          (merge_bytes_split Endian 4 4 v1 v2 v ∧
            (Int64.min_signed <= v ∧ v <= Int64.max_signed) ∧ aligned_4 p))
          (CRules.sepcon (store_uint CRules p v1) (store_uint CRules (p + 4) v2))) := by
  exact store_number_split Arch Endian CRules 4 4 4 4
    (valid_signed_value 8) (valid_unsigned_value 4) (valid_unsigned_value 4)
    (fun x w => (Int64.min_signed ≤ w ∧ w ≤ Int64.max_signed) ∧ aligned_4 x)
    (unsigned_value_of_bytes Endian) (unsigned_value_of_bytes Endian)
    (valid_object_8_split_4 (Arch := Arch)) (signed64_object_facts (Arch := Arch))
    (fun bytes => unsigned_value_of_bytes_spec Endian 4 bytes (by decide))
    (fun bytes => unsigned_value_of_bytes_spec Endian 4 bytes (by decide)) p v

theorem store_uint64_store_int (CRules : SeparationLogicSig) (p v : Int) :
    CRules.derivable1 (store_uint64 CRules p v)
      (CRules.exp Int fun v1 => CRules.exp Int fun v2 =>
        CRules.andp (CRules.coq_prop
          (merge_bytes_split Endian 4 4 v1 v2 v ∧
            (0 <= v ∧ v <= Int64.max_unsigned) ∧ aligned_4 p))
          (CRules.sepcon (store_int CRules p v1) (store_int CRules (p + 4) v2))) := by
  exact store_number_split Arch Endian CRules 4 4 4 4
    (valid_unsigned_value 8) (valid_signed_value 4) (valid_signed_value 4)
    (fun x w => (0 ≤ w ∧ w ≤ Int64.max_unsigned) ∧ aligned_4 x)
    (signed_value_of_bytes Endian) (signed_value_of_bytes Endian)
    (valid_object_8_split_4 (Arch := Arch)) (unsigned64_object_facts (Arch := Arch))
    (fun bytes => signed_value_of_bytes_spec Endian 4 bytes (by decide))
    (fun bytes => signed_value_of_bytes_spec Endian 4 bytes (by decide)) p v

theorem store_byte_store_byte_noinit (CRules : SeparationLogicSig) (p v : Int) :
    CRules.derivable1 (store_byte CRules p v) (store_byte_noninit CRules p) := by
  intro state h
  exact CRules.mstore_mstore_noninit p v state h

theorem store_2byte_store_2byte_noinit (CRules : SeparationLogicSig) (p v : Int) :
    CRules.derivable1 (store_2byte CRules p v) (store_2byte_noninit CRules p) := by
  unfold DerivedPredSig.store_2byte store_2byte_noninit
  apply Automation.exp_left_rule
  intro z1
  apply Automation.exp_left_rule
  intro z2
  apply coq_prop_andp_left
  intro _
  exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
    (store_byte_store_byte_noinit CRules p z1)
    (store_byte_store_byte_noinit CRules (p + 1) z2)

theorem store_4byte_store_4byte_noinit (CRules : SeparationLogicSig) (p v : Int) :
    CRules.derivable1 (store_4byte CRules p v) (store_4byte_noninit CRules p) := by
  unfold DerivedPredSig.store_4byte store_4byte_noninit
  apply Automation.exp_left_rule
  intro z1
  apply Automation.exp_left_rule
  intro z2
  apply Automation.exp_left_rule
  intro z3
  apply Automation.exp_left_rule
  intro z4
  apply coq_prop_andp_left
  intro _
  exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
    (store_byte_store_byte_noinit CRules p z1)
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (store_byte_store_byte_noinit CRules (p + 1) z2)
      (CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (store_byte_store_byte_noinit CRules (p + 2) z3)
        (store_byte_store_byte_noinit CRules (p + 3) z4)))

theorem store_8byte_store_8byte_noinit (CRules : SeparationLogicSig) (p v : Int) :
    CRules.derivable1 (store_8byte CRules p v) (store_8byte_noninit CRules p) := by
  unfold DerivedPredSig.store_8byte store_8byte_noninit
  apply Automation.exp_left_rule
  intro z1
  apply Automation.exp_left_rule
  intro z2
  apply Automation.exp_left_rule
  intro z3
  apply Automation.exp_left_rule
  intro z4
  apply Automation.exp_left_rule
  intro z5
  apply Automation.exp_left_rule
  intro z6
  apply Automation.exp_left_rule
  intro z7
  apply Automation.exp_left_rule
  intro z8
  apply coq_prop_andp_left
  intro _
  exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
    (store_byte_store_byte_noinit CRules p z1)
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (store_byte_store_byte_noinit CRules (p + 1) z2)
      (CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (store_byte_store_byte_noinit CRules (p + 2) z3)
        (CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (store_byte_store_byte_noinit CRules (p + 3) z4)
          (CRules.toContext.derivable1_sepcon_mono _ _ _ _
            (store_byte_store_byte_noinit CRules (p + 4) z5)
            (CRules.toContext.derivable1_sepcon_mono _ _ _ _
              (store_byte_store_byte_noinit CRules (p + 5) z6)
              (CRules.toContext.derivable1_sepcon_mono _ _ _ _
                (store_byte_store_byte_noinit CRules (p + 6) z7)
                (store_byte_store_byte_noinit CRules (p + 7) z8)))))))

theorem store_bytes_store_bytes_noninit (CRules : SeparationLogicSig)
    (n : Nat) (p : Int) (bytes : Vector Int n) :
    CRules.derivable1 (store_bytes CRules p n bytes)
      (store_bytes_noninit CRules p n) := by
  induction n generalizing p with
  | zero =>
      intro state h
      exact h
  | succ n ih =>
      intro state h
      rcases h with ⟨left, right, hjoin, hhead, htail⟩
      exact ⟨left, right, hjoin,
        CRules.mstore_mstore_noninit p
          (SimpleC.SL.CArch.vector_head bytes) left hhead,
        ih (p + 1) (SimpleC.SL.CArch.vector_tail bytes) right htail⟩

theorem store_16byte_store_16byte_noinit (CRules : SeparationLogicSig) (p v : Int) :
    CRules.derivable1 (store_16byte CRules p v) (store_16byte_noninit CRules p) := by
  unfold DerivedPredSig.store_16byte store_16byte_noninit
  apply Automation.exp_left_rule
  intro bytes
  apply coq_prop_andp_left
  intro _
  exact store_bytes_store_bytes_noninit CRules 16 p bytes

theorem store_ptr_undef_store_ptr (CRules : SeparationLogicSig) (p v : Int) :
    CRules.derivable1 (store_ptr CRules p v) (undef_store_ptr CRules p) := by
  intro state h
  exact ⟨h.1.1, store_bytes_Z_undef_store_bytes Endian CRules p _ v state h.2⟩

theorem store_int_range (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_int CRules x v)
      (CRules.coq_prop (Int.min_signed <= v ∧ v <= Int.max_signed)) := by
  intro _ h
  have hv : (-2147483648 : Int) ≤ v ∧ v < 2147483648 := h.1.2
  change (-2147483648 : Int) ≤ v ∧ v ≤ 2147483647
  omega

theorem store_int_undef_store_int (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_int CRules x v) (undef_store_int CRules x) := by
  exact store_int_forget Arch Endian CRules 4 4 x v

theorem store_char_range (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_char CRules x v)
      (CRules.coq_prop (Byte.min_signed <= v ∧ v <= Byte.max_signed)) := by
  intro _ h
  have hv : (-128 : Int) ≤ v ∧ v < 128 := h.1.2
  change (-128 : Int) ≤ v ∧ v ≤ 127
  omega

theorem store_char_undef_store_char (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_char CRules x v) (undef_store_char CRules x) := by
  exact store_int_forget Arch Endian CRules 1 1 x v

theorem store_short_range (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_short CRules x v)
      (CRules.coq_prop (-32768 <= v ∧ v <= 32767)) := by
  intro _ h
  have hv : (-32768 : Int) ≤ v ∧ v < 32768 := h.1.2
  change (-32768 : Int) ≤ v ∧ v ≤ 32767
  omega

theorem store_short_undef_store_short (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_short CRules x v) (undef_store_short CRules x) := by
  exact store_int_forget Arch Endian CRules 2 2 x v

theorem store_int64_range (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_int64 CRules x v)
      (CRules.coq_prop (Int64.min_signed <= v ∧ v <= Int64.max_signed)) := by
  intro _ h
  have hv : (-9223372036854775808 : Int) ≤ v ∧ v < 9223372036854775808 := h.1.2
  change (-9223372036854775808 : Int) ≤ v ∧ v ≤ 9223372036854775807
  omega

theorem store_int64_undef_store_int64 (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_int64 CRules x v) (undef_store_int64 CRules x) := by
  exact store_int_forget Arch Endian CRules 8 4 x v

theorem store_uint_range (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_uint CRules x v)
      (CRules.coq_prop (0 <= v ∧ v <= Int.max_unsigned)) := by
  intro _ h
  have hv : (0 : Int) ≤ v ∧ v < 4294967296 := h.1.2
  change (0 : Int) ≤ v ∧ v ≤ 4294967295
  omega

theorem store_uint_undef_store_uint (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_uint CRules x v) (undef_store_uint CRules x) := by
  exact store_uint_forget Arch Endian CRules 4 4 x v

theorem store_uchar_range (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_uchar CRules x v)
      (CRules.coq_prop (0 <= v ∧ v <= Byte.max_unsigned)) := by
  intro _ h
  have hv : (0 : Int) ≤ v ∧ v < 256 := h.1.2
  change (0 : Int) ≤ v ∧ v ≤ 255
  omega

theorem store_uchar_undef_store_uchar (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_uchar CRules x v) (undef_store_uchar CRules x) := by
  exact store_uint_forget Arch Endian CRules 1 1 x v

theorem store_bool_undef_store_bool (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_bool CRules x v) (undef_store_bool CRules x) := by
  intro state h
  exact ⟨h.1.1, store_byte_store_byte_noinit CRules x v state h.2⟩

theorem valid_store_bool (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_bool CRules x v) (CRules.coq_prop (0 <= v ∧ v <= 1)) := by
  intro _ h
  change 0 <= v ∧ v <= 1
  rcases h.1.2 with hzero | hone <;> omega

theorem store_ushort_range (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_ushort CRules x v)
      (CRules.coq_prop (0 <= v ∧ v <= 65535)) := by
  intro _ h
  have hv : (0 : Int) ≤ v ∧ v < 65536 := h.1.2
  change (0 : Int) ≤ v ∧ v ≤ 65535
  omega

theorem store_ushort_undef_store_ushort (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_ushort CRules x v) (undef_store_ushort CRules x) := by
  exact store_uint_forget Arch Endian CRules 2 2 x v

theorem store_uint64_range (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_uint64 CRules x v)
      (CRules.coq_prop (0 <= v ∧ v <= Int64.max_unsigned)) := by
  intro _ h
  have hv : (0 : Int) ≤ v ∧ v < 18446744073709551616 := h.1.2
  change (0 : Int) ≤ v ∧ v ≤ 18446744073709551615
  omega

theorem store_uint64_undef_store_uint64 (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_uint64 CRules x v) (undef_store_uint64 CRules x) := by
  exact store_uint_forget Arch Endian CRules 8 4 x v

set_option maxRecDepth 4096 in
theorem store_int128_range (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_int128 CRules x v)
      (CRules.coq_prop
        (SimpleC.SL.IntLib.Int128.min_signed <= v ∧
          v <= SimpleC.SL.IntLib.Int128.max_signed)) := by
  intro _ h
  have hv : (-170141183460469231731687303715884105728 : Int) ≤ v ∧ v < 170141183460469231731687303715884105728 := h.1.2
  change (-170141183460469231731687303715884105728 : Int) ≤ v ∧ v ≤ 170141183460469231731687303715884105727
  omega

theorem store_int128_undef_store_int128
    (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_int128 CRules x v) (undef_store_int128 CRules x) := by
  exact store_int_forget Arch Endian CRules 16 4 x v

set_option maxRecDepth 4096 in
theorem store_uint128_range (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_uint128 CRules x v)
      (CRules.coq_prop
        (0 <= v ∧ v <= SimpleC.SL.IntLib.Int128.max_unsigned)) := by
  intro _ h
  have hv : (0 : Int) ≤ v ∧ v < 340282366920938463463374607431768211456 := h.1.2
  change (0 : Int) ≤ v ∧ v ≤ 340282366920938463463374607431768211455
  omega

theorem store_uint128_undef_store_uint128
    (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_uint128 CRules x v) (undef_store_uint128 CRules x) := by
  exact store_uint_forget Arch Endian CRules 16 4 x v

theorem store_float_undef_store_float
    (CRules : SeparationLogicSig) (x : Int) (v : fp32) :
    CRules.derivable1 (store_float CRules x v) (undef_store_float CRules x) := by
  intro state h
  exact ⟨h.1.1, store_bytes_Z_undef_store_bytes Endian CRules x 4 _ state h.2⟩

theorem store_double_undef_store_double
    (CRules : SeparationLogicSig) (x : Int) (v : fp64) :
    CRules.derivable1 (store_double CRules x v) (undef_store_double CRules x) := by
  intro state h
  exact ⟨h.1.1, store_bytes_Z_undef_store_bytes Endian CRules x 8 _ state h.2⟩

theorem store_long_double_undef_store_long_double
    (CRules : SeparationLogicSig) (x : Int) (v : fp128) :
    CRules.derivable1 (store_long_double CRules x v)
      (undef_store_long_double CRules x) := by
  intro state h
  exact ⟨h.1.1, store_bytes_Z_undef_store_bytes Endian CRules x 16 _ state h.2⟩

theorem store_finite_float_undef_store_finite_float
    (CRules : SeparationLogicSig) (x : Int) (v : fp32) :
    CRules.derivable1 (store_finite_float CRules x v)
      (undef_store_finite_float CRules x) := by
  intro state h
  exact store_float_undef_store_float CRules x v state h.2

theorem store_finite_double_undef_store_finite_double
    (CRules : SeparationLogicSig) (x : Int) (v : fp64) :
    CRules.derivable1 (store_finite_double CRules x v)
      (undef_store_finite_double CRules x) := by
  intro state h
  exact store_double_undef_store_double CRules x v state h.2

theorem store_finite_long_double_undef_store_finite_long_double
    (CRules : SeparationLogicSig) (x : Int) (v : fp128) :
    CRules.derivable1 (store_finite_long_double CRules x v)
      (undef_store_finite_long_double CRules x) := by
  intro state h
  exact store_long_double_undef_store_long_double CRules x v state h.2

theorem poly_store_poly_undef_store (CRules : SeparationLogicSig)
    (x : Int) (ty : front_end_type) (v : Int) :
    CRules.derivable1 (poly_store CRules ty x v) (poly_undef_store CRules ty x) := by
  cases ty with
  | FET_struct _ | FET_union _ | FET_enum _ | FET_alias _ =>
      exact CRules.toContext.derivable1_refl _
  | FET_int => exact store_int_undef_store_int CRules x v
  | FET_bool => exact store_bool_undef_store_bool CRules x v
  | FET_char => exact store_char_undef_store_char CRules x v
  | FET_int64 => exact store_int64_undef_store_int64 CRules x v
  | FET_short => exact store_short_undef_store_short CRules x v
  | FET_uint => exact store_uint_undef_store_uint CRules x v
  | FET_uchar => exact store_uchar_undef_store_uchar CRules x v
  | FET_uint64 => exact store_uint64_undef_store_uint64 CRules x v
  | FET_int128 => exact store_int128_undef_store_int128 CRules x v
  | FET_uint128 => exact store_uint128_undef_store_uint128 CRules x v
  | FET_ushort => exact store_ushort_undef_store_ushort CRules x v
  | FET_float => exact store_float_undef_store_float CRules x (fp32_of_bits v)
  | FET_double => exact store_double_undef_store_double CRules x (fp64_of_bits v)
  | FET_long_double =>
      exact store_long_double_undef_store_long_double CRules x (fp128_of_bits v)
  | FET_ptr => exact store_ptr_undef_store_ptr CRules x v

theorem typed_poly_store_poly_undef_store (CRules : SeparationLogicSig)
    (x : Int) (ty : front_end_type) (v : front_end_type_value ty) :
    CRules.derivable1 (typed_poly_store CRules ty x v) (poly_undef_store CRules ty x) := by
  cases ty with
  | FET_struct _ | FET_union _ | FET_enum _ | FET_alias _ =>
      exact CRules.toContext.derivable1_refl _
  | FET_int => exact store_int_undef_store_int CRules x v
  | FET_bool => exact store_bool_undef_store_bool CRules x v
  | FET_char => exact store_char_undef_store_char CRules x v
  | FET_int64 => exact store_int64_undef_store_int64 CRules x v
  | FET_short => exact store_short_undef_store_short CRules x v
  | FET_uint => exact store_uint_undef_store_uint CRules x v
  | FET_uchar => exact store_uchar_undef_store_uchar CRules x v
  | FET_uint64 => exact store_uint64_undef_store_uint64 CRules x v
  | FET_int128 => exact store_int128_undef_store_int128 CRules x v
  | FET_uint128 => exact store_uint128_undef_store_uint128 CRules x v
  | FET_ushort => exact store_ushort_undef_store_ushort CRules x v
  | FET_float => exact store_float_undef_store_float CRules x v
  | FET_double => exact store_double_undef_store_double CRules x v
  | FET_long_double => exact store_long_double_undef_store_long_double CRules x v
  | FET_ptr => exact store_ptr_undef_store_ptr CRules x v

theorem dup_mstore (CRules : SeparationLogicSig) (x v1 v2 : Int) :
    CRules.derivable1
      (CRules.sepcon (CRules.mstore x v1) (CRules.mstore x v2))
      (CRules.coq_prop False) := by
  have hinit (v : Int) :
      CRules.derivable1 (CRules.mstore x v) (CRules.mstore_noninit x) := by
    intro state h
    exact CRules.mstore_mstore_noninit x v state h
  exact CRules.toContext.derivable1_trans _ _ _
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _ (hinit v1) (hinit v2))
    (CRules.dup_mstore_noninit x)

theorem dup_store_byte_noninit (CRules : SeparationLogicSig) (x : Int) :
    CRules.derivable1
      (CRules.sepcon (store_byte_noninit CRules x) (store_byte_noninit CRules x))
      (CRules.coq_prop False) :=
  CRules.dup_mstore_noninit x

theorem dup_store_byte (CRules : SeparationLogicSig) (x v1 v2 : Int) :
    CRules.derivable1
      (CRules.sepcon (store_byte CRules x v1) (store_byte CRules x v2))
      (CRules.coq_prop False) :=
  dup_mstore CRules x v1 v2

theorem dup_store_2bytes_noninit (CRules : SeparationLogicSig) (x : Int) :
    CRules.derivable1
      (CRules.sepcon (store_2byte_noninit CRules x) (store_2byte_noninit CRules x))
      (CRules.coq_prop False) := by
  unfold store_2byte_noninit
  exact dup_sepcon_prefix CRules _ _ (dup_store_byte_noninit CRules x)

theorem dup_store_2bytes (CRules : SeparationLogicSig) (x v1 v2 : Int) :
    CRules.derivable1
      (CRules.sepcon (store_2byte CRules x v1) (store_2byte CRules x v2))
      (CRules.coq_prop False) := by
  exact CRules.toContext.derivable1_trans _ _ _
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (store_2byte_store_2byte_noinit CRules x v1)
      (store_2byte_store_2byte_noinit CRules x v2))
    (dup_store_2bytes_noninit CRules x)

theorem dup_store_4bytes_noninit (CRules : SeparationLogicSig) (x : Int) :
    CRules.derivable1
      (CRules.sepcon (store_4byte_noninit CRules x) (store_4byte_noninit CRules x))
      (CRules.coq_prop False) := by
  unfold store_4byte_noninit
  exact dup_sepcon_prefix CRules _ _ (dup_store_byte_noninit CRules x)

theorem dup_store_4bytes (CRules : SeparationLogicSig) (x v1 v2 : Int) :
    CRules.derivable1
      (CRules.sepcon (store_4byte CRules x v1) (store_4byte CRules x v2))
      (CRules.coq_prop False) := by
  exact CRules.toContext.derivable1_trans _ _ _
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (store_4byte_store_4byte_noinit CRules x v1)
      (store_4byte_store_4byte_noinit CRules x v2))
    (dup_store_4bytes_noninit CRules x)

theorem dup_store_8bytes_noninit (CRules : SeparationLogicSig) (x : Int) :
    CRules.derivable1
      (CRules.sepcon (store_8byte_noninit CRules x) (store_8byte_noninit CRules x))
      (CRules.coq_prop False) := by
  unfold store_8byte_noninit
  exact dup_sepcon_prefix CRules _ _ (dup_store_byte_noninit CRules x)

theorem dup_store_8bytes (CRules : SeparationLogicSig) (x v1 v2 : Int) :
    CRules.derivable1
      (CRules.sepcon (store_8byte CRules x v1) (store_8byte CRules x v2))
      (CRules.coq_prop False) := by
  exact CRules.toContext.derivable1_trans _ _ _
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (store_8byte_store_8byte_noinit CRules x v1)
      (store_8byte_store_8byte_noinit CRules x v2))
    (dup_store_8bytes_noninit CRules x)

theorem dup_undef_store_int (CRules : SeparationLogicSig) (x : Int) :
    CRules.derivable1
      (CRules.sepcon (undef_store_int CRules x) (undef_store_int CRules x))
      (CRules.coq_prop False) := by
  exact undef_store_int_exclusive Arch CRules 4 4 x (by decide)

theorem dup_store_int (CRules : SeparationLogicSig) (x v1 v2 : Int) :
    CRules.derivable1
      (CRules.sepcon (store_int CRules x v1) (store_int CRules x v2))
      (CRules.coq_prop False) := by
  exact CRules.toContext.derivable1_trans _ _ _
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (store_int_undef_store_int CRules x v1)
      (store_int_undef_store_int CRules x v2))
    (dup_undef_store_int CRules x)

theorem dup_undef_store_ptr (CRules : SeparationLogicSig) (x : Int) :
    CRules.derivable1
      (CRules.sepcon (undef_store_ptr CRules x) (undef_store_ptr CRules x))
      (CRules.coq_prop False) := by
  intro state ⟨s1, s2, hj, h1, h2⟩
  have hp : 0 < (DerivedPredSig.sizeof_front_end_type Arch FET_ptr).toNat := by
    have h := Arch.ptr_size_pos
    change 0 < Arch.ptr_size
    change 0 < (Arch.ptr_size : Int) at h
    omega
  exact dup_undef_store_bytes CRules x _ hp state ⟨s1, s2, hj, h1.2, h2.2⟩

theorem dup_store_ptr (CRules : SeparationLogicSig) (x v1 v2 : Int) :
    CRules.derivable1
      (CRules.sepcon (store_ptr CRules x v1) (store_ptr CRules x v2))
      (CRules.coq_prop False) := by
  exact CRules.toContext.derivable1_trans _ _ _
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (store_ptr_undef_store_ptr CRules x v1)
      (store_ptr_undef_store_ptr CRules x v2))
    (dup_undef_store_ptr CRules x)

theorem store_byte_cast (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_byte CRules x v)
      (store_byte CRules x (signed_last_nbits v 8)) :=
  store_byte_eqm CRules x v (signed_last_nbits v 8) (UByte_cast_correct v)

theorem store_byte_cast' (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_byte CRules x v)
      (store_byte CRules x (unsigned_last_nbits v 8)) :=
  store_byte_eqm CRules x v (unsigned_last_nbits v 8) (Byte_cast_correct v)

theorem store_char_cast (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_char CRules x v)
      (store_uchar CRules x (unsigned_last_nbits v 8)) :=
  store_int_to_uint Arch Endian CRules 1 1 x v (by decide)

theorem store_uchar_cast (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_uchar CRules x v)
      (store_char CRules x (signed_last_nbits v 8)) :=
  store_uint_to_int Arch Endian CRules 1 1 x v (by decide)

theorem store_short_cast (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_short CRules x v)
      (store_ushort CRules x (unsigned_last_nbits v 16)) :=
  store_int_to_uint Arch Endian CRules 2 2 x v (by decide)

theorem store_ushort_cast (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_ushort CRules x v)
      (store_short CRules x (signed_last_nbits v 16)) :=
  store_uint_to_int Arch Endian CRules 2 2 x v (by decide)

theorem store_int_cast (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_int CRules x v)
      (store_uint CRules x (unsigned_last_nbits v 32)) :=
  store_int_to_uint Arch Endian CRules 4 4 x v (by decide)

theorem store_uint_cast (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_uint CRules x v)
      (store_int CRules x (signed_last_nbits v 32)) :=
  store_uint_to_int Arch Endian CRules 4 4 x v (by decide)

theorem store_int64_cast (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_int64 CRules x v)
      (store_uint64 CRules x (unsigned_last_nbits v 64)) :=
  store_int_to_uint Arch Endian CRules 8 4 x v (by decide)

theorem store_uint64_cast (CRules : SeparationLogicSig) (x v : Int) :
    CRules.derivable1 (store_uint64 CRules x v)
      (store_int64 CRules x (signed_last_nbits v 64)) :=
  store_uint_to_int Arch Endian CRules 8 4 x v (by decide)

theorem store_int_store_char (CRules : SeparationLogicSig) (p v : Int) :
    CRules.logic_equiv (store_int CRules p v)
      (CRules.exp Int fun v1 => CRules.exp Int fun v2 =>
        CRules.exp Int fun v3 => CRules.exp Int fun v4 =>
          CRules.andp (CRules.coq_prop (merge_int v1 v2 v3 v4 v))
            (CRules.andp
              (CRules.coq_prop (Int.min_signed <= v ∧ v <= Int.max_signed))
              (CRules.andp (CRules.coq_prop (aligned_4 p))
                (CRules.sepcon (store_char CRules p v1)
                  (CRules.sepcon (store_char CRules (p + 1) v2)
                    (CRules.sepcon (store_char CRules (p + 2) v3)
                      (store_char CRules (p + 3) v4))))))) := by
  have h := store_number_as_char_bytes Arch Endian CRules 4 4 (valid_signed_value 4) p v (by decide)
  have hc := CRules.toContext.logic_equiv_trans _ _ _ h (byte_vector_ex_equiv CRules 4 _)
  have hpure : valid_signed_value 4 v = (Int.min_signed ≤ v ∧ v ≤ Int.max_signed) := by
    apply propext
    change ((-2147483648 : Int) ≤ v ∧ v < 2147483648) ↔ ((-2147483648 : Int) ≤ v ∧ v ≤ 2147483647)
    omega
  have halign : Arch.aligned 4 p = aligned_4 p := by
    simp only [CArchSig.aligned, aligned_4, Z.modulo, Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 4)]
  have hemp (P : CRules.expr) : CRules.sepcon P CRules.emp = P :=
    funext fun m => propext ⟨(CRules.toContext.logic_equiv_sepcon_emp P).1 m, (CRules.toContext.logic_equiv_sepcon_emp P).2 m⟩
  have hp (P Q : Prop) (R : CRules.expr) :
      CRules.andp (CRules.coq_prop (P ∧ Q)) R =
        CRules.andp (CRules.coq_prop P) (CRules.andp (CRules.coq_prop Q) R) := by
    funext m; apply propext; exact and_assoc
  simpa only [DerivedPredSig.store_int, store_integer, byte_vector_ex,
    store_bytes_as, vector_head_cons, vector_tail_cons, Int.add_assoc, hemp, hpure, halign, hp] using hc

theorem store_uint_store_char (CRules : SeparationLogicSig) (p v : Int) :
    CRules.logic_equiv (store_uint CRules p v)
      (CRules.exp Int fun v1 => CRules.exp Int fun v2 =>
        CRules.exp Int fun v3 => CRules.exp Int fun v4 =>
          CRules.andp (CRules.coq_prop (merge_int v1 v2 v3 v4 v))
            (CRules.andp (CRules.coq_prop (0 <= v ∧ v <= Int.max_unsigned))
              (CRules.andp (CRules.coq_prop (aligned_4 p))
                (CRules.sepcon (store_char CRules p v1)
                  (CRules.sepcon (store_char CRules (p + 1) v2)
                    (CRules.sepcon (store_char CRules (p + 2) v3)
                      (store_char CRules (p + 3) v4))))))) := by
  have h := store_number_as_char_bytes Arch Endian CRules 4 4 (valid_unsigned_value 4) p v (by decide)
  have hc := CRules.toContext.logic_equiv_trans _ _ _ h (byte_vector_ex_equiv CRules 4 _)
  have hpure : valid_unsigned_value 4 v = (0 ≤ v ∧ v ≤ Int.max_unsigned) := by
    apply propext
    change ((0 : Int) ≤ v ∧ v < 4294967296) ↔ ((0 : Int) ≤ v ∧ v ≤ 4294967295)
    omega
  have halign : Arch.aligned 4 p = aligned_4 p := by
    simp only [CArchSig.aligned, aligned_4, Z.modulo, Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 4)]
  have hemp (P : CRules.expr) : CRules.sepcon P CRules.emp = P :=
    funext fun m => propext ⟨(CRules.toContext.logic_equiv_sepcon_emp P).1 m, (CRules.toContext.logic_equiv_sepcon_emp P).2 m⟩
  have hp (P Q : Prop) (R : CRules.expr) :
      CRules.andp (CRules.coq_prop (P ∧ Q)) R =
        CRules.andp (CRules.coq_prop P) (CRules.andp (CRules.coq_prop Q) R) := by
    funext m; apply propext; exact and_assoc
  simpa only [DerivedPredSig.store_uint, store_uinteger, byte_vector_ex,
    store_bytes_as, vector_head_cons, vector_tail_cons, Int.add_assoc, hemp, hpure, halign, hp] using hc

theorem undef_store_uint_undef_store_char (CRules : SeparationLogicSig) (p : Int) :
    CRules.logic_equiv (undef_store_uint CRules p)
      (CRules.andp (CRules.coq_prop (aligned_4 p))
        (CRules.sepcon (undef_store_char CRules p)
          (CRules.sepcon (undef_store_char CRules (p + 1))
            (CRules.sepcon (undef_store_char CRules (p + 2))
              (undef_store_char CRules (p + 3)))))) := by
  have h := undef_store_integer_as_chars Arch CRules 4 4 p #v[0,0,0,0] (by decide)
  have hemp (P : CRules.expr) : CRules.sepcon P CRules.emp = P :=
    funext fun m => propext ⟨(CRules.toContext.logic_equiv_sepcon_emp P).1 m, (CRules.toContext.logic_equiv_sepcon_emp P).2 m⟩
  have halign : Arch.aligned 4 p = aligned_4 p := by
    simp only [CArchSig.aligned, aligned_4, Z.modulo, Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 4)]
  simpa only [DerivedPredSig.undef_store_uint, store_bytes_as, Int.add_assoc, hemp, halign] using h

theorem undef_store_int_undef_store_char (CRules : SeparationLogicSig) (p : Int) :
    CRules.logic_equiv (undef_store_int CRules p)
      (CRules.andp (CRules.coq_prop (aligned_4 p))
        (CRules.sepcon (undef_store_char CRules p)
          (CRules.sepcon (undef_store_char CRules (p + 1))
            (CRules.sepcon (undef_store_char CRules (p + 2))
              (undef_store_char CRules (p + 3)))))) := by
  simpa [DerivedPredSig.undef_store_int,
    DerivedPredSig.undef_store_uint] using
    undef_store_uint_undef_store_char CRules p

private theorem byte_vector_ex_eight (C : SeparationLogicSig) (F : Vector Int 8 → C.expr) :
    byte_vector_ex C 8 F =
      C.exp Int (fun a => C.exp Int (fun b => C.exp Int (fun c => C.exp Int (fun d =>
      C.exp Int (fun e => C.exp Int (fun f => C.exp Int (fun g => C.exp Int (fun h => F #v[a,b,c,d,e,f,g,h]))))))))  := by
  apply congrArg (C.exp Int); funext a
  apply congrArg (C.exp Int); funext b
  apply congrArg (C.exp Int); funext c
  apply congrArg (C.exp Int); funext d
  apply congrArg (C.exp Int); funext e
  apply congrArg (C.exp Int); funext f
  apply congrArg (C.exp Int); funext g
  apply congrArg (C.exp Int); funext h
  apply congrArg F
  apply Vector.toList_inj.mp
  simp only [vector_cons, SimpleC.SL.CArch.vector_cons, Vector.toList_cast, Vector.toList_append]
  rfl


private theorem store_bytes_as_eight (C : SeparationLogicSig) (B : Int → Int → C.expr)
    (x a b c d e f g h : Int) :
    store_bytes_as C B x 8 #v[a,b,c,d,e,f,g,h] =
      C.sepcon (B x a) (C.sepcon (B (x+1) b) (C.sepcon (B (x+2) c)
      (C.sepcon (B (x+3) d) (C.sepcon (B (x+4) e) (C.sepcon (B (x+5) f)
      (C.sepcon (B (x+6) g) (C.sepcon (B (x+7) h) C.emp))))))) := by
  simp only [store_bytes_as, Int.add_assoc]
  rfl

set_option maxHeartbeats 400000 in
theorem store_int64_store_char (CRules : SeparationLogicSig) (p v : Int) :
    CRules.logic_equiv (store_int64 CRules p v)
      (CRules.exp Int fun v1 => CRules.exp Int fun v2 => CRules.exp Int fun v3 =>
        CRules.exp Int fun v4 => CRules.exp Int fun v5 => CRules.exp Int fun v6 =>
        CRules.exp Int fun v7 => CRules.exp Int fun v8 =>
          CRules.andp (CRules.coq_prop (merge_int64 v1 v2 v3 v4 v5 v6 v7 v8 v))
            (CRules.andp
              (CRules.coq_prop (Int64.min_signed <= v ∧ v <= Int64.max_signed))
              (CRules.andp (CRules.coq_prop (aligned_4 p))
                (CRules.sepcon (store_char CRules p v1)
                  (CRules.sepcon (store_char CRules (p + 1) v2)
                    (CRules.sepcon (store_char CRules (p + 2) v3)
                      (CRules.sepcon (store_char CRules (p + 3) v4)
                        (CRules.sepcon (store_char CRules (p + 4) v5)
                          (CRules.sepcon (store_char CRules (p + 5) v6)
                            (CRules.sepcon (store_char CRules (p + 6) v7)
                              (store_char CRules (p + 7) v8))))))))))) := by
  have h := store_number_as_char_bytes Arch Endian CRules 8 4 (valid_signed_value 8) p v (by decide)
  have hc := CRules.toContext.logic_equiv_trans _ _ _ h (byte_vector_ex_equiv CRules 8 _)
  have hpure : valid_signed_value 8 v = (Int64.min_signed ≤ v ∧ v ≤ Int64.max_signed) := by
    apply propext
    change ((-9223372036854775808 : Int) ≤ v ∧ v < 9223372036854775808) ↔ ((-9223372036854775808 : Int) ≤ v ∧ v ≤ 9223372036854775807)
    omega
  have halign : Arch.aligned 4 p = aligned_4 p := by
    simp only [CArchSig.aligned, aligned_4, Z.modulo, Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 4)]
  have hemp (P : CRules.expr) : CRules.sepcon P CRules.emp = P :=
    funext fun m => propext ⟨(CRules.toContext.logic_equiv_sepcon_emp P).1 m, (CRules.toContext.logic_equiv_sepcon_emp P).2 m⟩
  have hp (P Q : Prop) (R : CRules.expr) :
      CRules.andp (CRules.coq_prop (P ∧ Q)) R =
        CRules.andp (CRules.coq_prop P) (CRules.andp (CRules.coq_prop Q) R) := by
    funext m; apply propext; exact and_assoc
  simpa only [DerivedPredSig.store_int64, store_integer, byte_vector_ex_eight,
    store_bytes_as_eight, Int.add_assoc, hemp, hpure, halign, hp] using hc

set_option maxHeartbeats 400000 in
theorem store_uint64_store_uchar (CRules : SeparationLogicSig) (p v : Int) :
    CRules.logic_equiv (store_uint64 CRules p v)
      (CRules.exp Int fun v1 => CRules.exp Int fun v2 => CRules.exp Int fun v3 =>
        CRules.exp Int fun v4 => CRules.exp Int fun v5 => CRules.exp Int fun v6 =>
        CRules.exp Int fun v7 => CRules.exp Int fun v8 =>
          CRules.andp (CRules.coq_prop (merge_int64 v1 v2 v3 v4 v5 v6 v7 v8 v))
            (CRules.andp (CRules.coq_prop (0 <= v ∧ v <= Int64.max_unsigned))
              (CRules.andp (CRules.coq_prop (aligned_4 p))
                (CRules.sepcon (store_uchar CRules p v1)
                  (CRules.sepcon (store_uchar CRules (p + 1) v2)
                    (CRules.sepcon (store_uchar CRules (p + 2) v3)
                      (CRules.sepcon (store_uchar CRules (p + 3) v4)
                        (CRules.sepcon (store_uchar CRules (p + 4) v5)
                          (CRules.sepcon (store_uchar CRules (p + 5) v6)
                            (CRules.sepcon (store_uchar CRules (p + 6) v7)
                              (store_uchar CRules (p + 7) v8))))))))))) := by
  have h := store_number_as_uchar_bytes Arch Endian CRules 8 4 (valid_unsigned_value 8) p v (by decide)
  have hc := CRules.toContext.logic_equiv_trans _ _ _ h (byte_vector_ex_equiv CRules 8 _)
  have hpure : valid_unsigned_value 8 v = (0 ≤ v ∧ v ≤ Int64.max_unsigned) := by
    apply propext
    change ((0 : Int) ≤ v ∧ v < 18446744073709551616) ↔ ((0 : Int) ≤ v ∧ v ≤ 18446744073709551615)
    omega
  have halign : Arch.aligned 4 p = aligned_4 p := by
    simp only [CArchSig.aligned, aligned_4, Z.modulo, Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 4)]
  have hemp (P : CRules.expr) : CRules.sepcon P CRules.emp = P :=
    funext fun m => propext ⟨(CRules.toContext.logic_equiv_sepcon_emp P).1 m, (CRules.toContext.logic_equiv_sepcon_emp P).2 m⟩
  have hp (P Q : Prop) (R : CRules.expr) :
      CRules.andp (CRules.coq_prop (P ∧ Q)) R =
        CRules.andp (CRules.coq_prop P) (CRules.andp (CRules.coq_prop Q) R) := by
    funext m; apply propext; exact and_assoc
  simpa only [DerivedPredSig.store_uint64, store_uinteger, byte_vector_ex_eight,
    store_bytes_as_eight, Int.add_assoc, hemp, hpure, halign, hp] using hc

set_option maxHeartbeats 400000 in
theorem store_int64_store_uchar (CRules : SeparationLogicSig) (p v : Int) :
    CRules.logic_equiv (store_int64 CRules p v)
      (CRules.exp Int fun v1 => CRules.exp Int fun v2 => CRules.exp Int fun v3 =>
        CRules.exp Int fun v4 => CRules.exp Int fun v5 => CRules.exp Int fun v6 =>
        CRules.exp Int fun v7 => CRules.exp Int fun v8 =>
          CRules.andp (CRules.coq_prop (merge_int64 v1 v2 v3 v4 v5 v6 v7 v8 v))
            (CRules.andp
              (CRules.coq_prop (Int64.min_signed <= v ∧ v <= Int64.max_signed))
              (CRules.andp (CRules.coq_prop (aligned_4 p))
                (CRules.sepcon (store_uchar CRules p v1)
                  (CRules.sepcon (store_uchar CRules (p + 1) v2)
                    (CRules.sepcon (store_uchar CRules (p + 2) v3)
                      (CRules.sepcon (store_uchar CRules (p + 3) v4)
                        (CRules.sepcon (store_uchar CRules (p + 4) v5)
                          (CRules.sepcon (store_uchar CRules (p + 5) v6)
                            (CRules.sepcon (store_uchar CRules (p + 6) v7)
                              (store_uchar CRules (p + 7) v8))))))))))) := by
  have h := store_number_as_uchar_bytes Arch Endian CRules 8 4 (valid_signed_value 8) p v (by decide)
  have hc := CRules.toContext.logic_equiv_trans _ _ _ h (byte_vector_ex_equiv CRules 8 _)
  have hpure : valid_signed_value 8 v = (Int64.min_signed ≤ v ∧ v ≤ Int64.max_signed) := by
    apply propext
    change ((-9223372036854775808 : Int) ≤ v ∧ v < 9223372036854775808) ↔ ((-9223372036854775808 : Int) ≤ v ∧ v ≤ 9223372036854775807)
    omega
  have halign : Arch.aligned 4 p = aligned_4 p := by
    simp only [CArchSig.aligned, aligned_4, Z.modulo, Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 4)]
  have hemp (P : CRules.expr) : CRules.sepcon P CRules.emp = P :=
    funext fun m => propext ⟨(CRules.toContext.logic_equiv_sepcon_emp P).1 m, (CRules.toContext.logic_equiv_sepcon_emp P).2 m⟩
  have hp (P Q : Prop) (R : CRules.expr) :
      CRules.andp (CRules.coq_prop (P ∧ Q)) R =
        CRules.andp (CRules.coq_prop P) (CRules.andp (CRules.coq_prop Q) R) := by
    funext m; apply propext; exact and_assoc
  simpa only [DerivedPredSig.store_int64, store_integer, byte_vector_ex_eight,
    store_bytes_as_eight, Int.add_assoc, hemp, hpure, halign, hp] using hc

set_option maxHeartbeats 400000 in
theorem store_uint64_store_char (CRules : SeparationLogicSig) (p v : Int) :
    CRules.logic_equiv (store_uint64 CRules p v)
      (CRules.exp Int fun v1 => CRules.exp Int fun v2 => CRules.exp Int fun v3 =>
        CRules.exp Int fun v4 => CRules.exp Int fun v5 => CRules.exp Int fun v6 =>
        CRules.exp Int fun v7 => CRules.exp Int fun v8 =>
          CRules.andp (CRules.coq_prop (merge_int64 v1 v2 v3 v4 v5 v6 v7 v8 v))
            (CRules.andp (CRules.coq_prop (0 <= v ∧ v <= Int64.max_unsigned))
              (CRules.andp (CRules.coq_prop (aligned_4 p))
                (CRules.sepcon (store_char CRules p v1)
                  (CRules.sepcon (store_char CRules (p + 1) v2)
                    (CRules.sepcon (store_char CRules (p + 2) v3)
                      (CRules.sepcon (store_char CRules (p + 3) v4)
                        (CRules.sepcon (store_char CRules (p + 4) v5)
                          (CRules.sepcon (store_char CRules (p + 5) v6)
                            (CRules.sepcon (store_char CRules (p + 6) v7)
                              (store_char CRules (p + 7) v8))))))))))) := by
  have h := store_number_as_char_bytes Arch Endian CRules 8 4 (valid_unsigned_value 8) p v (by decide)
  have hc := CRules.toContext.logic_equiv_trans _ _ _ h (byte_vector_ex_equiv CRules 8 _)
  have hpure : valid_unsigned_value 8 v = (0 ≤ v ∧ v ≤ Int64.max_unsigned) := by
    apply propext
    change ((0 : Int) ≤ v ∧ v < 18446744073709551616) ↔ ((0 : Int) ≤ v ∧ v ≤ 18446744073709551615)
    omega
  have halign : Arch.aligned 4 p = aligned_4 p := by
    simp only [CArchSig.aligned, aligned_4, Z.modulo, Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 4)]
  have hemp (P : CRules.expr) : CRules.sepcon P CRules.emp = P :=
    funext fun m => propext ⟨(CRules.toContext.logic_equiv_sepcon_emp P).1 m, (CRules.toContext.logic_equiv_sepcon_emp P).2 m⟩
  have hp (P Q : Prop) (R : CRules.expr) :
      CRules.andp (CRules.coq_prop (P ∧ Q)) R =
        CRules.andp (CRules.coq_prop P) (CRules.andp (CRules.coq_prop Q) R) := by
    funext m; apply propext; exact and_assoc
  simpa only [DerivedPredSig.store_uint64, store_uinteger, byte_vector_ex_eight,
    store_bytes_as_eight, Int.add_assoc, hemp, hpure, halign, hp] using hc

end Canonical

end SimpleC.SL.StoreAux.StoreLibSig
