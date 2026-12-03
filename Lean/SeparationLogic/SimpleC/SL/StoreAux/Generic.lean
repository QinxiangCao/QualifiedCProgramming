import SimpleC.SL.StoreAux.Core

namespace SimpleC.SL.StoreAux.StoreLibSig

open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CArch
open Unifysl.LogicGenerator.demo932
open scoped SimpleC.SL.SAC

private theorem sepcon_right_mono [SacContext]
    (P : SacContext.rules.expr) {Q R : SacContext.rules.expr}
    (h : SacContext.rules.derivable1 Q R) :
    SacContext.rules.derivable1
      (SacContext.rules.sepcon P Q) (SacContext.rules.sepcon P R) :=
  SacContext.rules.toContext.derivable1_sepcon_mono P P Q R
    (SacContext.rules.toContext.derivable1_refl P) h

private theorem store_byte_equiv_store_n_bytes_Z_proof [SacContext]
    (Arch : CArchSig) (Endian : CEndianSig) (a v : Int) :
    SacContext.rules.logic_equiv
      (store_byte SacContext.rules a v)
      (store_n_bytes_Z Arch Endian SacContext.rules a 1 v) := by
  constructor
  · Exists (vector_cons v #v[])
    simp only [store_n_bytes, vector_head_cons]
    apply split_pure_and_spatial_goals
    · exact SacContext.rules.toContext.derivable1_sepcon_emp_r _
    · apply dump_spatial_left
      exact (Endian.merge_byte_equiv_merge_n_bytes v v).mp (Byte.eqm_refl v)
  · Intros bytes
    rename_i hmerge
    rw [← vector_cons_eta bytes] at hmerge ⊢
    simp only [store_n_bytes, vector_head_cons] at ⊢
    exact SacContext.rules.toContext.derivable1_trans _ _ _
      (SacContext.rules.toContext.derivable1_sepcon_emp_l _)
      (store_byte_eqm SacContext.rules _ _ _ <|
        (Endian.merge_byte_equiv_merge_n_bytes _ _).mpr hmerge)

theorem store_byte_equiv_store_n_bytes_Z (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig) (a v : Int) :
    CRules.logic_equiv
      (store_byte CRules a v)
      (store_n_bytes_Z Arch Endian CRules a 1 v) := by
  letI : SacContext := ⟨CRules⟩
  exact store_byte_equiv_store_n_bytes_Z_proof Arch Endian a v

private theorem store_2byte_equiv_store_n_bytes_Z_proof [SacContext]
    (Arch : CArchSig) (Endian : CEndianSig) (a v : Int) :
    SacContext.rules.logic_equiv
      (store_2byte Endian SacContext.rules a v)
      (store_n_bytes_Z Arch Endian SacContext.rules a 2 v) := by
  constructor
  · Intros z1 z2
    rename_i hmerge
    Exists (vector_cons z1 (vector_cons z2 #v[]))
    simp only [store_n_bytes, vector_head_cons, vector_tail_cons]
    apply split_pure_and_spatial_goals
    · exact sepcon_right_mono (store_byte SacContext.rules a z1)
        (SacContext.rules.toContext.derivable1_sepcon_emp_r _)
    · apply dump_spatial_left
      exact (merge_short_equiv_merge_n_bytes Endian z1 z2 v).mp hmerge
  · Intros bytes
    rename_i hmerge
    rw [← vector_cons_eta bytes] at hmerge ⊢
    rw [← vector_cons_eta (vector_tail bytes)] at hmerge ⊢
    simp only [store_n_bytes, vector_head_cons, vector_tail_cons] at ⊢
    refine Automation.exp_right_rule (CRules := SacContext.rules) (vector_head bytes) ?_
    refine Automation.exp_right_rule (CRules := SacContext.rules)
      (vector_head (vector_tail bytes)) ?_
    apply split_pure_and_spatial_goals
    · exact sepcon_right_mono
        (store_byte SacContext.rules a (vector_head bytes))
        (SacContext.rules.toContext.derivable1_sepcon_emp_l _)
    · apply dump_spatial_left
      exact (merge_short_equiv_merge_n_bytes Endian
        (vector_head bytes) (vector_head (vector_tail bytes)) v).mpr hmerge

theorem store_2byte_equiv_store_n_bytes_Z (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig) (a v : Int) :
    CRules.logic_equiv
      (store_2byte Endian CRules a v)
      (store_n_bytes_Z Arch Endian CRules a 2 v) := by
  letI : SacContext := ⟨CRules⟩
  exact store_2byte_equiv_store_n_bytes_Z_proof Arch Endian a v

set_option maxHeartbeats 1000000 in
private theorem store_4byte_equiv_store_n_bytes_Z_proof [SacContext]
    (Arch : CArchSig) (Endian : CEndianSig) (a v : Int) :
    SacContext.rules.logic_equiv
      (store_4byte Endian SacContext.rules a v)
      (store_n_bytes_Z Arch Endian SacContext.rules a 4 v) := by
  constructor
  · Intros z1 z2 z3 z4
    rename_i hmerge
    Exists (vector_cons z1 (vector_cons z2 (vector_cons z3 (vector_cons z4 #v[]))))
    simp only [store_n_bytes, vector_head_cons, vector_tail_cons, Int.add_assoc]
    apply split_pure_and_spatial_goals
    · exact sepcon_right_mono (store_byte SacContext.rules a z1) <|
        sepcon_right_mono (store_byte SacContext.rules (a + 1) z2) <|
          sepcon_right_mono (store_byte SacContext.rules (a + 2) z3) <|
            SacContext.rules.toContext.derivable1_sepcon_emp_r _
    · apply dump_spatial_left
      exact (merge_int_equiv_merge_n_bytes Endian z1 z2 z3 z4 v).mp hmerge
  · Intros bytes
    rename_i hmerge
    rw [← vector_cons_eta bytes] at hmerge ⊢
    rw [← vector_cons_eta (vector_tail bytes)] at hmerge ⊢
    rw [← vector_cons_eta (vector_tail (vector_tail bytes))] at hmerge ⊢
    rw [← vector_cons_eta (vector_tail (vector_tail (vector_tail bytes)))] at hmerge ⊢
    simp only [store_n_bytes, vector_head_cons, vector_tail_cons, Int.add_assoc] at ⊢
    refine Automation.exp_right_rule (CRules := SacContext.rules) (vector_head bytes) ?_
    refine Automation.exp_right_rule (CRules := SacContext.rules)
      (vector_head (vector_tail bytes)) ?_
    refine Automation.exp_right_rule (CRules := SacContext.rules)
      (vector_head (vector_tail (vector_tail bytes))) ?_
    refine Automation.exp_right_rule (CRules := SacContext.rules)
      (vector_head (vector_tail (vector_tail (vector_tail bytes)))) ?_
    apply split_pure_and_spatial_goals
    · exact sepcon_right_mono
        (store_byte SacContext.rules a (vector_head bytes)) <|
        sepcon_right_mono
          (store_byte SacContext.rules (a + 1) (vector_head (vector_tail bytes))) <|
          sepcon_right_mono
            (store_byte SacContext.rules (a + 2)
              (vector_head (vector_tail (vector_tail bytes)))) <|
            SacContext.rules.toContext.derivable1_sepcon_emp_l _
    · apply dump_spatial_left
      exact (merge_int_equiv_merge_n_bytes Endian
        (vector_head bytes) (vector_head (vector_tail bytes))
        (vector_head (vector_tail (vector_tail bytes)))
        (vector_head (vector_tail (vector_tail (vector_tail bytes)))) v).mpr hmerge

theorem store_4byte_equiv_store_n_bytes_Z (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig) (a v : Int) :
    CRules.logic_equiv
      (store_4byte Endian CRules a v)
      (store_n_bytes_Z Arch Endian CRules a 4 v) := by
  letI : SacContext := ⟨CRules⟩
  exact store_4byte_equiv_store_n_bytes_Z_proof Arch Endian a v

private theorem vector8_eta (bytes : Vector Int 8) :
    bytes = DerivedPredSig.vec8 bytes[0] bytes[1] bytes[2] bytes[3]
      bytes[4] bytes[5] bytes[6] bytes[7] := by
  apply Vector.ext
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
      i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    omega
  rcases hcases with h | h | h | h | h | h | h | h <;> subst i <;> rfl

set_option maxHeartbeats 2000000 in
private theorem store_8byte_equiv_store_n_bytes_Z_proof [SacContext]
    (Arch : CArchSig) (Endian : CEndianSig) (a v : Int) :
    SacContext.rules.logic_equiv
      (store_8byte Endian SacContext.rules a v)
      (store_n_bytes_Z Arch Endian SacContext.rules a 8 v) := by
  constructor
  · intro state h
    rcases h with ⟨z1, z2, z3, z4, z5, z6, z7, z8, hmerge, hstores⟩
    let bytes := DerivedPredSig.vec8 z1 z2 z3 z4 z5 z6 z7 z8
    refine ⟨bytes, ?_, ?_⟩
    · exact (merge_int64_equiv_merge_n_bytes Endian
        z1 z2 z3 z4 z5 z6 z7 z8 v).mp hmerge
    · have hspatial := sepcon_right_mono (store_byte SacContext.rules a z1) <|
        sepcon_right_mono (store_byte SacContext.rules (a + 1) z2) <|
          sepcon_right_mono (store_byte SacContext.rules (a + 2) z3) <|
            sepcon_right_mono (store_byte SacContext.rules (a + 3) z4) <|
              sepcon_right_mono (store_byte SacContext.rules (a + 4) z5) <|
                sepcon_right_mono (store_byte SacContext.rules (a + 5) z6) <|
                  sepcon_right_mono (store_byte SacContext.rules (a + 6) z7) <|
                    SacContext.rules.toContext.derivable1_sepcon_emp_r
                      (store_byte SacContext.rules (a + 7) z8)
      simpa only [bytes, store_n_bytes, DerivedPredSig.vec8,
        SimpleC.SL.CArch.vector_head, SimpleC.SL.CArch.vector_tail,
        Int.add_assoc] using hspatial state hstores
  · intro state h
    rcases h with ⟨bytes, hmerge, hstores⟩
    have heta := vector8_eta bytes
    rw [heta] at hmerge hstores
    let z1 := bytes[0]
    let z2 := bytes[1]
    let z3 := bytes[2]
    let z4 := bytes[3]
    let z5 := bytes[4]
    let z6 := bytes[5]
    let z7 := bytes[6]
    let z8 := bytes[7]
    refine ⟨z1, z2, z3, z4, z5, z6, z7, z8, ?_, ?_⟩
    · exact (merge_int64_equiv_merge_n_bytes Endian
        z1 z2 z3 z4 z5 z6 z7 z8 v).mpr hmerge
    · have hspatial := sepcon_right_mono (store_byte SacContext.rules a z1) <|
        sepcon_right_mono (store_byte SacContext.rules (a + 1) z2) <|
          sepcon_right_mono (store_byte SacContext.rules (a + 2) z3) <|
            sepcon_right_mono (store_byte SacContext.rules (a + 3) z4) <|
              sepcon_right_mono (store_byte SacContext.rules (a + 4) z5) <|
                sepcon_right_mono (store_byte SacContext.rules (a + 5) z6) <|
                  sepcon_right_mono (store_byte SacContext.rules (a + 6) z7) <|
                    SacContext.rules.toContext.derivable1_sepcon_emp_l
                      (store_byte SacContext.rules (a + 7) z8)
      have hstores' :
          SacContext.rules.sepcon (store_byte SacContext.rules a z1)
            (SacContext.rules.sepcon (store_byte SacContext.rules (a + 1) z2)
              (SacContext.rules.sepcon (store_byte SacContext.rules (a + 2) z3)
                (SacContext.rules.sepcon (store_byte SacContext.rules (a + 3) z4)
                  (SacContext.rules.sepcon (store_byte SacContext.rules (a + 4) z5)
                    (SacContext.rules.sepcon (store_byte SacContext.rules (a + 5) z6)
                      (SacContext.rules.sepcon (store_byte SacContext.rules (a + 6) z7)
                        (SacContext.rules.sepcon
                          (store_byte SacContext.rules (a + 7) z8)
                          SacContext.rules.emp))))))) state := by
        simpa only [z1, z2, z3, z4, z5, z6, z7, z8, store_n_bytes,
          DerivedPredSig.vec8, SimpleC.SL.CArch.vector_head,
          SimpleC.SL.CArch.vector_tail, Int.add_assoc] using hstores
      exact hspatial state hstores'

theorem store_8byte_equiv_store_n_bytes_Z (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig) (a v : Int) :
    CRules.logic_equiv
      (store_8byte Endian CRules a v)
      (store_n_bytes_Z Arch Endian CRules a 8 v) := by
  letI : SacContext := ⟨CRules⟩
  exact store_8byte_equiv_store_n_bytes_Z_proof Arch Endian a v


-- Generic storage core (byte count and alignment remain explicit).
theorem store_bytes_eqm (CRules : SeparationLogicSig) (n : Nat) (x : Int)
    (bytes bytes' : Vector Int n) (h : CArch.byte_vector_eqm n bytes bytes') :
    CRules.derivable1 (store_bytes CRules x n bytes) (store_bytes CRules x n bytes') := by
  induction n generalizing x with
  | zero => exact fun _ h => h
  | succ n ih =>
    exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (store_byte_eqm CRules _ _ _ h.1) (ih (x + 1) _ _ h.2)

def byte_vector_ex (CRules : SeparationLogicSig) : (n : Nat) → (Vector Int n → CRules.expr) → CRules.expr
  | 0, F => F #v[]
  | n + 1, F => CRules.exp Int fun z => byte_vector_ex CRules n (fun tail => F (vector_cons z tail))

theorem byte_vector_ex_equiv (CRules : SeparationLogicSig) (n : Nat)
    (F : Vector Int n → CRules.expr) :
    CRules.logic_equiv (CRules.exp (Vector Int n) F) (byte_vector_ex CRules n F) := by
  induction n with
  | zero =>
    constructor
    · intro m ⟨bytes, hb⟩
      have he : bytes = #v[] := Vector.ext (by intro i hi; omega)
      simpa [he, byte_vector_ex] using hb
    · intro m hb; exact ⟨#v[], hb⟩
  | succ n ih =>
    constructor
    · intro m ⟨bytes, hb⟩
      refine ⟨vector_head bytes, (ih _).1 m ⟨vector_tail bytes, ?_⟩⟩
      simpa only [vector_cons_eta] using hb
    · intro m ⟨z, hz⟩
      obtain ⟨tail, ht⟩ := (ih _).2 m hz
      exact ⟨vector_cons z tail, ht⟩

theorem store_bytes_Z_curried (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (n : Nat) (x v : Int) :
    CRules.logic_equiv (store_bytes_Z Endian CRules x n v)
      (byte_vector_ex CRules n (fun bytes => CRules.andp
        (CRules.coq_prop (merge_n_bytes Endian n bytes v)) (store_bytes CRules x n bytes))) :=
  byte_vector_ex_equiv CRules n _

theorem store_byte_undef_store_byte (CRules : SeparationLogicSig) (p v : Int) :
    CRules.derivable1 (store_byte CRules p v) (undef_store_byte CRules p) :=
  CRules.mstore_mstore_noninit p v

theorem store_bytes_undef_store_bytes (CRules : SeparationLogicSig)
    (a : Int) (len : Nat) (bytes : Vector Int len) :
    CRules.derivable1 (store_bytes CRules a len bytes) (undef_store_bytes CRules a len) := by
  induction len generalizing a with
  | zero => exact fun _ h => h
  | succ n ih =>
    exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (store_byte_undef_store_byte CRules _ _) (ih (a + 1) _)

theorem store_bytes_Z_undef_store_bytes (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (a : Int) (len : Nat) (v : Int) :
    CRules.derivable1 (store_bytes_Z Endian CRules a len v) (undef_store_bytes CRules a len) := by
  intro m ⟨bytes, _, hs⟩
  exact store_bytes_undef_store_bytes CRules a len bytes m hs

theorem store_byte_equiv_store_bytes_Z (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (a v : Int) : CRules.logic_equiv (store_byte CRules a v) (store_bytes_Z Endian CRules a 1 v) :=
  store_byte_equiv_store_n_bytes_Z Arch32 Endian CRules a v

theorem store_bytes_Z_value_eqm (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (x : Int) (n : Nat) (v v' : Int)
    (h : Z.modulo v (Z.pow 2 (8 * Int.ofNat n)) = Z.modulo v' (Z.pow 2 (8 * Int.ofNat n))) :
    CRules.derivable1 (store_bytes_Z Endian CRules x n v) (store_bytes_Z Endian CRules x n v') := by
  intro m ⟨bytes, hm, hs⟩
  exact ⟨bytes, Endian.merge_n_bytes_value_eqm n bytes v v' h hm, hs⟩

theorem store_number_change (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (P Q : Int → Prop) (n : Nat) (align x v v' : Int) (hr : P v → Q v')
    (hm : Z.modulo v (Z.pow 2 (8 * Int.ofNat n)) = Z.modulo v' (Z.pow 2 (8 * Int.ofNat n))) :
    CRules.derivable1
      (CRules.andp (CRules.coq_prop (valid_object Arch x (Int.ofNat n) align ∧ P v)) (store_bytes_Z Endian CRules x n v))
      (CRules.andp (CRules.coq_prop (valid_object Arch x (Int.ofNat n) align ∧ Q v')) (store_bytes_Z Endian CRules x n v')) := by
  intro m ⟨⟨ho, hp⟩, hs⟩
  exact ⟨⟨ho, hr hp⟩, store_bytes_Z_value_eqm Endian CRules x n v v' hm m hs⟩

theorem store_number_valid_object (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (P : Int → Prop) (n : Nat) (align x v : Int) :
    CRules.derivable1
      (CRules.andp (CRules.coq_prop (valid_object Arch x (Int.ofNat n) align ∧ P v)) (store_bytes_Z Endian CRules x n v))
      (CRules.coq_prop (valid_object Arch x (Int.ofNat n) align)) := fun _ h => h.1.1

theorem store_number_value_range (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (P : Int → Prop) (n : Nat) (align x v : Int) :
    CRules.derivable1
      (CRules.andp (CRules.coq_prop (valid_object Arch x (Int.ofNat n) align ∧ P v)) (store_bytes_Z Endian CRules x n v))
      (CRules.coq_prop (P v)) := fun _ h => h.1.2

theorem store_number_forget (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (P : Int → Prop) (n : Nat) (align x v : Int) :
    CRules.derivable1
      (CRules.andp (CRules.coq_prop (valid_object Arch x (Int.ofNat n) align ∧ P v)) (store_bytes_Z Endian CRules x n v))
      (undef_store_integer Arch CRules n align x) := by
  intro m h
  exact ⟨h.1.1, store_bytes_Z_undef_store_bytes Endian CRules x n v m h.2⟩

theorem store_int_valid_object (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (n : Nat) (align x v : Int) :
    CRules.derivable1 (store_integer Arch Endian CRules n align x v)
      (CRules.coq_prop (valid_object Arch x (Int.ofNat n) align)) := fun _ h => h.1.1

theorem store_int_value_range (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (n : Nat) (align x v : Int) :
    CRules.derivable1 (store_integer Arch Endian CRules n align x v)
      (CRules.coq_prop (valid_signed_value n v)) := fun _ h => h.1.2

theorem store_int_forget (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (n : Nat) (align x v : Int) :
    CRules.derivable1 (store_integer Arch Endian CRules n align x v)
      (undef_store_integer Arch CRules n align x) :=
  store_number_forget Arch Endian CRules (valid_signed_value n) n align x v

theorem store_uint_valid_object (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (n : Nat) (align x v : Int) :
    CRules.derivable1 (store_uinteger Arch Endian CRules n align x v)
      (CRules.coq_prop (valid_object Arch x (Int.ofNat n) align)) := fun _ h => h.1.1

theorem store_uint_value_range (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (n : Nat) (align x v : Int) :
    CRules.derivable1 (store_uinteger Arch Endian CRules n align x v)
      (CRules.coq_prop (valid_unsigned_value n v)) := fun _ h => h.1.2

theorem store_uint_forget (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (n : Nat) (align x v : Int) :
    CRules.derivable1 (store_uinteger Arch Endian CRules n align x v)
      (undef_store_integer Arch CRules n align x) :=
  store_number_forget Arch Endian CRules (valid_unsigned_value n) n align x v

theorem undef_store_int_valid_object (Arch : CArchSig) (CRules : SeparationLogicSig)
    (n : Nat) (align x : Int) :
    CRules.derivable1 (undef_store_integer Arch CRules n align x)
      (CRules.coq_prop (valid_object Arch x (Int.ofNat n) align)) := fun _ h => h.1


open SimpleC.SL.IntLib

private theorem storage_equiv_eq (C : SeparationLogicSig) {P Q : C.expr}
    (h : C.logic_equiv P Q) : P = Q := funext fun m => propext ⟨h.1 m, h.2 m⟩

private theorem vector_head_append {n m : Nat} (left : Vector Int (n + 1)) (right : Vector Int m) :
    vector_head (n := n + m) ((left ++ right).cast (by omega)) = vector_head left := by
  simp [vector_head, CArch.vector_head, Vector.getElem_append]

private theorem vector_tail_append {n m : Nat} (left : Vector Int (n + 1)) (right : Vector Int m) :
    vector_tail (n := n + m) ((left ++ right).cast (by omega)) = vector_tail left ++ right := by
  apply Vector.ext
  intro i hi
  simp only [vector_tail, CArch.vector_tail, Vector.getElem_ofFn, Vector.getElem_cast,
    Vector.getElem_append]
  simp only [Nat.add_lt_add_iff_right, Nat.add_sub_add_right]

private theorem store_bytes_cast (C : SeparationLogicSig) (x : Int)
    {n m : Nat} (h : n = m) (bytes : Vector Int n) :
    store_bytes C x m (bytes.cast h) = store_bytes C x n bytes := by
  cases h
  rfl

theorem store_bytes_append (C : SeparationLogicSig) (n m : Nat) (x : Int)
    (left : Vector Int n) (right : Vector Int m) :
    C.logic_equiv (store_bytes C x (n + m) (left ++ right))
      (C.sepcon (store_bytes C x n left) (store_bytes C (x + Int.ofNat n) m right)) := by
  have he : store_bytes C x (n + m) (left ++ right) =
      C.sepcon (store_bytes C x n left) (store_bytes C (x + Int.ofNat n) m right) := by
    induction n generalizing x with
    | zero =>
      have hl : left = #v[] := Vector.ext (by intro i hi; omega)
      subst left
      simp only [Vector.empty_append, store_bytes_cast]
      change store_bytes C x m right = C.sepcon C.emp (store_bytes C (x + 0) m right)
      rw [Int.add_zero]
      have hc := storage_equiv_eq C (C.toContext.logic_equiv_sepcon_comm C.emp (store_bytes C x m right))
      exact (storage_equiv_eq C (C.toContext.logic_equiv_sepcon_emp _)).symm.trans hc.symm
    | succ n ih =>
      have hrec : store_bytes C x (n + 1 + m) (left ++ right) =
          C.sepcon (store_byte C x (vector_head left))
            (store_bytes C (x + 1) (n + m) (vector_tail left ++ right)) := by
        rw [← store_bytes_cast C x (show n + 1 + m = n + m + 1 by omega) (left ++ right)]
        change C.sepcon (store_byte C x (vector_head ((left ++ right).cast _)))
          (store_bytes C (x + 1) (n + m) (vector_tail ((left ++ right).cast _))) = _
        rw [vector_head_append, vector_tail_append]
      rw [hrec, ih]
      have heq : x + Int.ofNat (n + 1) = x + 1 + Int.ofNat n := by
        change x + (↑(n + 1) : Int) = x + 1 + (n : Int)
        omega
      rw [heq]
      exact storage_equiv_eq C (C.toContext.logic_equiv_sepcon_assoc _ _ _)
  rw [he]
  exact ⟨fun _ h => h, fun _ h => h⟩

theorem store_bytes_Z_split (E : CEndianSig) (C : SeparationLogicSig)
    (n m : Nat) (x v : Int) :
    C.logic_equiv (store_bytes_Z E C x (n + m) v)
      (C.exp (Vector Int n) fun left => C.exp (Vector Int m) fun right =>
        C.andp (C.coq_prop (merge_n_bytes E (n + m) (left ++ right) v))
          (C.sepcon (store_bytes C x n left) (store_bytes C (x + Int.ofNat n) m right))) := by
  constructor
  · intro state ⟨bytes, hm, hs⟩
    let left : Vector Int n := Vector.ofFn fun i => bytes[i.val]
    let right : Vector Int m := Vector.ofFn fun i => bytes[n + i.val]
    have he : left ++ right = bytes := by
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_append, left, right, Vector.getElem_ofFn]
      split <;> first | rfl | (congr 1; omega)
    refine ⟨left, right, ?_, ?_⟩
    · simpa only [he] using hm
    · apply (store_bytes_append C n m x left right).1 state
      simpa only [he] using hs
  · intro state ⟨left, right, hm, hs⟩
    exact ⟨left ++ right, hm, (store_bytes_append C n m x left right).2 state hs⟩

theorem store_int_to_uint (A : CArchSig) (E : CEndianSig) (C : SeparationLogicSig)
    (n : Nat) (align x v : Int) (hn : 0 < n) :
    C.derivable1 (store_integer A E C n align x v)
      (store_uinteger A E C n align x (unsigned_last_nbits v (8 * Int.ofNat n))) := by
  apply store_number_change A E C
  · intro _; exact unsigned_Lastnbits_range _ _ (by change 0 < 8 * (n : Int); omega)
  · exact unsigned_Lastnbits_mod_correct _ _ (by change 0 < 8 * (n : Int); omega)

theorem store_uint_to_int (A : CArchSig) (E : CEndianSig) (C : SeparationLogicSig)
    (n : Nat) (align x v : Int) (hn : 0 < n) :
    C.derivable1 (store_uinteger A E C n align x v)
      (store_integer A E C n align x (signed_last_nbits v (8 * Int.ofNat n))) := by
  apply store_number_change A E C
  · intro _; exact signed_Lastnbits_range _ _ (by change 0 < 8 * (n : Int); omega)
  · exact signed_Lastnbits_mod_correct _ _ (by change 0 < 8 * (n : Int); omega)


def store_bytes_as (C : SeparationLogicSig) (B : Int → Int → C.expr) (x : Int) :
    (n : Nat) → Vector Int n → C.expr
  | 0, _ => C.emp
  | n + 1, bytes => C.sepcon (B x (vector_head bytes))
      (store_bytes_as C B (x + 1) n (vector_tail bytes))

theorem valid_object_byte_parts (A : CArchSig) (n : Nat) (align x : Int)
    (h : valid_object A x (Int.ofNat (n + 1)) align) :
    valid_object A x 1 1 ∧ valid_object A (x + 1) (Int.ofNat n) 1 := by
  rcases h with ⟨⟨hx, _, hi⟩, _⟩
  change x + (↑(n + 1) : Int) - 1 ≤ A.addr_max_unsigned at hi
  constructor <;> constructor
  · exact ⟨hx, by decide, by omega⟩
  · exact Int.fmod_one x
  · exact ⟨by omega, Int.ofNat_zero_le n, by change x + 1 + (n : Int) - 1 ≤ _; omega⟩
  · exact Int.fmod_one (x + 1)

private theorem vector_tail_map (n : Nat) (bytes : Vector Int (n + 1)) (f : Int → Int) :
    vector_tail (bytes.map f) = (vector_tail bytes).map f := by
  apply Vector.ext
  intro i hi
  simp [vector_tail, CArch.vector_tail]

theorem store_bytes_as_forward (A : CArchSig) (C : SeparationLogicSig)
    (n : Nat) (x : Int) (bytes : Vector Int n) (align : Int)
    (B : Int → Int → C.expr) (normalize : Int → Int)
    (ho : valid_object A x (Int.ofNat n) align)
    (hb : ∀ y z, valid_object A y 1 1 → C.derivable1 (store_byte C y z) (B y (normalize z))) :
    C.derivable1 (store_bytes C x n bytes) (store_bytes_as C B x n (bytes.map normalize)) := by
  induction n generalizing x align with
  | zero => exact fun _ h => h
  | succ n ih =>
    obtain ⟨hh, ht⟩ := valid_object_byte_parts A n align x ho
    change C.derivable1 (C.sepcon _ _) (C.sepcon _ _)
    rw [vector_tail_map]
    exact C.toContext.derivable1_sepcon_mono _ _ _ _
      (by simpa only [vector_head, CArch.vector_head, Vector.getElem_map] using hb x (vector_head bytes) hh) (ih (x + 1) _ 1 ht)

theorem store_bytes_as_backward (C : SeparationLogicSig) (B : Int → Int → C.expr)
    (n : Nat) (x : Int) (bytes : Vector Int n)
    (hb : ∀ y z, C.derivable1 (B y z) (store_byte C y z)) :
    C.derivable1 (store_bytes_as C B x n bytes) (store_bytes C x n bytes) := by
  induction n generalizing x with
  | zero => exact fun _ h => h
  | succ n ih =>
    exact C.toContext.derivable1_sepcon_mono _ _ _ _
      (hb x (vector_head bytes)) (ih (x + 1) _)

theorem bytes_eqm_map (n : Nat) (bytes : Vector Int n) (normalize : Int → Int)
    (hn : ∀ z, Byte.eqm z (normalize z)) :
    CArch.byte_vector_eqm n bytes (bytes.map normalize) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change Byte.eqm _ _ ∧ CArch.byte_vector_eqm n _ _
    have ht : CArch.vector_tail (bytes.map normalize) = (CArch.vector_tail bytes).map normalize := vector_tail_map n bytes normalize
    rw [ht]
    exact ⟨by simpa only [vector_head, CArch.vector_head, Vector.getElem_map] using hn (vector_head bytes), ih _⟩

theorem store_bytes_as_bounds (A : CArchSig) (C : SeparationLogicSig)
    (B : Int → Int → C.expr) (n : Nat) (x : Int) (bytes : Vector Int n) (hn : 0 < n)
    (hb : ∀ y z, C.derivable1 (B y z) (C.coq_prop (valid_object A y 1 1))) :
    C.derivable1 (store_bytes_as C B x n bytes)
      (C.coq_prop (0 ≤ x ∧ x + Int.ofNat n - 1 ≤ A.addr_max_unsigned)) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    intro state ⟨s1, s2, _, h1, h2⟩
    have hh := hb x (vector_head bytes) s1 h1
    have hlo := hh.1.1
    cases n with
    | zero => exact ⟨hlo, hh.1.2.2⟩
    | succ n =>
      have ht := ih (x + 1) (vector_tail bytes) (by omega) s2 h2
      change 0 ≤ x ∧ x + (↑(n + 1 + 1) : Int) - 1 ≤ _
      change 0 ≤ x + 1 ∧ x + 1 + (↑(n + 1) : Int) - 1 ≤ _ at ht
      omega

theorem store_number_as_bytes (A : CArchSig) (E : CEndianSig) (C : SeparationLogicSig)
    (n : Nat) (align : Int) (P : Int → Prop) (B : Int → Int → C.expr)
    (R : Int → Int → Prop) (normalize : Int → Int) (hn : 0 < n)
    (hf : ∀ y z, valid_object A y 1 1 → C.derivable1 (store_byte C y z) (B y (normalize z)))
    (hb : ∀ y z, C.derivable1 (B y z) (store_byte C y z))
    (hbound : ∀ y z, C.derivable1 (B y z) (C.coq_prop (valid_object A y 1 1)))
    (heqm : ∀ z, Byte.eqm z (normalize z))
    (hr : ∀ x v, valid_object A x (Int.ofNat n) align ∧ P v → R x v)
    (hrecover : ∀ x v, R x v → P v ∧ A.aligned align x) (x v : Int) :
    C.logic_equiv
      (C.andp (C.coq_prop (valid_object A x (Int.ofNat n) align ∧ P v)) (store_bytes_Z E C x n v))
      (C.exp (Vector Int n) fun bytes =>
        C.andp (C.coq_prop (merge_n_bytes E n bytes v ∧ R x v)) (store_bytes_as C B x n bytes)) := by
  constructor
  · intro state ⟨hp, bytes, hm, hs⟩
    refine ⟨bytes.map normalize, ⟨?_, hr x v hp⟩, ?_⟩
    · exact E.merge_n_bytes_eqm n bytes _ v (bytes_eqm_map n bytes normalize heqm) hm
    · exact store_bytes_as_forward A C n x bytes align B normalize hp.1 hf state hs
  · intro state ⟨bytes, ⟨hm, hrx⟩, hs⟩
    have hbounds := store_bytes_as_bounds A C B n x bytes hn hbound state hs
    obtain ⟨hp, halign⟩ := hrecover x v hrx
    exact ⟨⟨⟨⟨hbounds.1, Int.ofNat_zero_le n, hbounds.2⟩, halign⟩, hp⟩,
      bytes, hm, store_bytes_as_backward C B n x bytes hb state hs⟩

theorem signed_byte_store_equiv (A : CArchSig) (E : CEndianSig) (C : SeparationLogicSig) (x z : Int) :
    C.logic_equiv
      (C.andp (C.coq_prop (valid_object A x 1 1 ∧ valid_signed_value 1 z)) (store_byte C x z))
      (store_char A E C x z) := by
  constructor
  · intro m h; exact ⟨h.1, (store_byte_equiv_store_bytes_Z E C x z).1 m h.2⟩
  · intro m h; exact ⟨h.1, (store_byte_equiv_store_bytes_Z E C x z).2 m h.2⟩

theorem unsigned_byte_store_equiv (A : CArchSig) (E : CEndianSig) (C : SeparationLogicSig) (x z : Int) :
    C.logic_equiv
      (C.andp (C.coq_prop (valid_object A x 1 1 ∧ valid_unsigned_value 1 z)) (store_byte C x z))
      (store_uchar A E C x z) := by
  constructor
  · intro m h; exact ⟨h.1, (store_byte_equiv_store_bytes_Z E C x z).1 m h.2⟩
  · intro m h; exact ⟨h.1, (store_byte_equiv_store_bytes_Z E C x z).2 m h.2⟩

theorem signed_byte_normalize (z : Int) :
    valid_signed_value 1 (Byte.signed (Byte.repr z)) ∧ Byte.eqm z (Byte.signed (Byte.repr z)) := by
  refine ⟨?_, Byte.eqm_signed_repr z⟩
  have h := Byte.signed_range (Byte.repr z)
  change -128 ≤ Byte.signed (Byte.repr z) ∧ Byte.signed (Byte.repr z) ≤ 127 at h
  change -128 ≤ Byte.signed (Byte.repr z) ∧ Byte.signed (Byte.repr z) < 128
  omega

theorem unsigned_byte_normalize (z : Int) :
    valid_unsigned_value 1 (Byte.unsigned (Byte.repr z)) ∧ Byte.eqm z (Byte.unsigned (Byte.repr z)) :=
  ⟨Byte.unsigned_range _, Zbits.eqmod_mod Byte.modulus z⟩

theorem store_number_as_poly_bytes (A : CArchSig) (E : CEndianSig) (C : SeparationLogicSig)
    (n : Nat) (align : Int) (P Q : Int → Prop) (B : Int → Int → C.expr)
    (normalize : Int → Int) (hn : 0 < n)
    (hnormalize : ∀ z, Q (normalize z) ∧ Byte.eqm z (normalize z))
    (hbyte : ∀ y z, C.logic_equiv
      (C.andp (C.coq_prop (valid_object A y 1 1 ∧ Q z)) (store_byte C y z)) (B y z))
    (x v : Int) :
    C.logic_equiv
      (C.andp (C.coq_prop (valid_object A x (Int.ofNat n) align ∧ P v)) (store_bytes_Z E C x n v))
      (C.exp (Vector Int n) fun bytes =>
        C.andp (C.coq_prop (merge_n_bytes E n bytes v ∧ P v ∧ A.aligned align x))
          (store_bytes_as C B x n bytes)) := by
  apply store_number_as_bytes A E C n align P B (fun x v => P v ∧ A.aligned align x) normalize hn
  · intro y z ho state hs
    exact (hbyte y (normalize z)).1 state
      ⟨⟨ho, (hnormalize z).1⟩, store_byte_eqm C y z _ (hnormalize z).2 state hs⟩
  · intro y z state hs; exact ((hbyte y z).2 state hs).2
  · intro y z state hs; exact ((hbyte y z).2 state hs).1.1
  · intro z; exact (hnormalize z).2
  · intro x v h; exact ⟨h.2, h.1.2⟩
  · intro x v h; exact h

theorem store_number_as_char_bytes (A : CArchSig) (E : CEndianSig) (C : SeparationLogicSig)
    (n : Nat) (align : Int) (P : Int → Prop) (x v : Int) (hn : 0 < n) :
    C.logic_equiv
      (C.andp (C.coq_prop (valid_object A x (Int.ofNat n) align ∧ P v)) (store_bytes_Z E C x n v))
      (C.exp (Vector Int n) fun bytes =>
        C.andp (C.coq_prop (merge_n_bytes E n bytes v ∧ P v ∧ A.aligned align x))
          (store_bytes_as C (store_char A E C) x n bytes)) :=
  store_number_as_poly_bytes A E C n align P (valid_signed_value 1) (store_char A E C)
    (fun z => Byte.signed (Byte.repr z)) hn signed_byte_normalize (signed_byte_store_equiv A E C) x v

theorem store_number_as_uchar_bytes (A : CArchSig) (E : CEndianSig) (C : SeparationLogicSig)
    (n : Nat) (align : Int) (P : Int → Prop) (x v : Int) (hn : 0 < n) :
    C.logic_equiv
      (C.andp (C.coq_prop (valid_object A x (Int.ofNat n) align ∧ P v)) (store_bytes_Z E C x n v))
      (C.exp (Vector Int n) fun bytes =>
        C.andp (C.coq_prop (merge_n_bytes E n bytes v ∧ P v ∧ A.aligned align x))
          (store_bytes_as C (store_uchar A E C) x n bytes)) :=
  store_number_as_poly_bytes A E C n align P (valid_unsigned_value 1) (store_uchar A E C)
    (fun z => Byte.unsigned (Byte.repr z)) hn unsigned_byte_normalize (unsigned_byte_store_equiv A E C) x v

def merge_bytes_split (E : CEndianSig) (n m : Nat) (w1 w2 v : Int) : Prop :=
  ∃ (left : Vector Int n) (right : Vector Int m),
    merge_n_bytes E n left w1 ∧ merge_n_bytes E m right w2 ∧ merge_n_bytes E (n + m) (left ++ right) v

def signed_value_of_bytes (E : CEndianSig) {n : Nat} (bytes : Vector Int n) : Int :=
  signed_last_nbits (E.n_bytes_to_Z n bytes) (8 * Int.ofNat n)

def unsigned_value_of_bytes (E : CEndianSig) {n : Nat} (bytes : Vector Int n) : Int :=
  unsigned_last_nbits (E.n_bytes_to_Z n bytes) (8 * Int.ofNat n)

theorem merge_signed_value_of_bytes (E : CEndianSig) (n : Nat) (bytes : Vector Int n) (hn : 0 < n) :
    merge_n_bytes E n bytes (signed_value_of_bytes E bytes) :=
  E.merge_n_bytes_value_eqm n bytes _ _
    (signed_Lastnbits_mod_correct _ _ (by change 0 < 8 * (n : Int); omega)) (E.merge_n_bytes_self n bytes)

theorem merge_unsigned_value_of_bytes (E : CEndianSig) (n : Nat) (bytes : Vector Int n) (hn : 0 < n) :
    merge_n_bytes E n bytes (unsigned_value_of_bytes E bytes) :=
  E.merge_n_bytes_value_eqm n bytes _ _
    (unsigned_Lastnbits_mod_correct _ _ (by change 0 < 8 * (n : Int); omega)) (E.merge_n_bytes_self n bytes)

theorem signed_value_of_bytes_range (E : CEndianSig) (n : Nat) (bytes : Vector Int n) (hn : 0 < n) :
    valid_signed_value n (signed_value_of_bytes E bytes) :=
  signed_Lastnbits_range _ _ (by change 0 < 8 * (n : Int); omega)

theorem unsigned_value_of_bytes_range (E : CEndianSig) (n : Nat) (bytes : Vector Int n) (hn : 0 < n) :
    valid_unsigned_value n (unsigned_value_of_bytes E bytes) :=
  unsigned_Lastnbits_range _ _ (by change 0 < 8 * (n : Int); omega)

theorem signed_value_of_bytes_spec (E : CEndianSig) (n : Nat) (bytes : Vector Int n) (hn : 0 < n) :
    valid_signed_value n (signed_value_of_bytes E bytes) ∧ merge_n_bytes E n bytes (signed_value_of_bytes E bytes) :=
  ⟨signed_value_of_bytes_range E n bytes hn, merge_signed_value_of_bytes E n bytes hn⟩

theorem unsigned_value_of_bytes_spec (E : CEndianSig) (n : Nat) (bytes : Vector Int n) (hn : 0 < n) :
    valid_unsigned_value n (unsigned_value_of_bytes E bytes) ∧ merge_n_bytes E n bytes (unsigned_value_of_bytes E bytes) :=
  ⟨unsigned_value_of_bytes_range E n bytes hn, merge_unsigned_value_of_bytes E n bytes hn⟩

theorem store_number_split (A : CArchSig) (E : CEndianSig) (C : SeparationLogicSig)
    (n m : Nat) (align child_align : Int) (P Q1 Q2 : Int → Prop) (R : Int → Int → Prop)
    (decode1 : Vector Int n → Int) (decode2 : Vector Int m → Int)
    (hobject : ∀ x, valid_object A x (Int.ofNat (n + m)) align →
      valid_object A x (Int.ofNat n) child_align ∧ valid_object A (x + Int.ofNat n) (Int.ofNat m) child_align)
    (hr : ∀ x v, valid_object A x (Int.ofNat (n + m)) align ∧ P v → R x v)
    (hd1 : ∀ bytes, Q1 (decode1 bytes) ∧ merge_n_bytes E n bytes (decode1 bytes))
    (hd2 : ∀ bytes, Q2 (decode2 bytes) ∧ merge_n_bytes E m bytes (decode2 bytes)) (x v : Int) :
    C.derivable1
      (C.andp (C.coq_prop (valid_object A x (Int.ofNat (n + m)) align ∧ P v)) (store_bytes_Z E C x (n + m) v))
      (C.exp Int fun w1 => C.exp Int fun w2 =>
        C.andp (C.coq_prop (merge_bytes_split E n m w1 w2 v ∧ R x v))
          (C.sepcon
            (C.andp (C.coq_prop (valid_object A x (Int.ofNat n) child_align ∧ Q1 w1)) (store_bytes_Z E C x n w1))
            (C.andp (C.coq_prop (valid_object A (x + Int.ofNat n) (Int.ofNat m) child_align ∧ Q2 w2))
              (store_bytes_Z E C (x + Int.ofNat n) m w2)))) := by
  intro state ⟨hp, hs⟩
  obtain ⟨left, right, hm, s1, s2, hj, h1, h2⟩ := (store_bytes_Z_split E C n m x v).1 state hs
  obtain ⟨ho1, ho2⟩ := hobject x hp.1
  have hl := hd1 left
  have hr' := hd2 right
  exact ⟨decode1 left, decode2 right, ⟨⟨left, right, hl.2, hr'.2, hm⟩, hr x v hp⟩,
    s1, s2, hj, ⟨⟨ho1, hl.1⟩, left, hl.2, h1⟩, ⟨⟨ho2, hr'.1⟩, right, hr'.2, h2⟩⟩


theorem store_int_expand (A : CArchSig) (E : CEndianSig) (C : SeparationLogicSig)
    (n : Nat) (align x v : Int) :
    C.logic_equiv (store_integer A E C n align x v)
      (C.andp (C.coq_prop ((0 ≤ x ∧ x + Int.ofNat n - 1 ≤ A.addr_max_unsigned ∧ A.aligned align x) ∧
        v ≤ Z.pow 2 (8 * Int.ofNat n - 1) - 1 ∧ v ≥ -Z.pow 2 (8 * Int.ofNat n - 1)))
        (store_bytes_Z E C x n v)) := by
  constructor
  · intro state ⟨⟨⟨⟨hx, _, hi⟩, ha⟩, hlo, hhi⟩, hs⟩
    exact ⟨⟨⟨hx, hi, ha⟩, by omega, hlo⟩, hs⟩
  · intro state ⟨⟨⟨hx, hi, ha⟩, hhi, hlo⟩, hs⟩
    exact ⟨⟨⟨⟨hx, Int.ofNat_zero_le n, hi⟩, ha⟩, hlo, by omega⟩, hs⟩

theorem store_uint_expand (A : CArchSig) (E : CEndianSig) (C : SeparationLogicSig)
    (n : Nat) (align x v : Int) :
    C.logic_equiv (store_uinteger A E C n align x v)
      (C.andp (C.coq_prop ((0 ≤ x ∧ x + Int.ofNat n - 1 ≤ A.addr_max_unsigned ∧ A.aligned align x) ∧
        v ≥ 0 ∧ v ≤ Z.pow 2 (8 * Int.ofNat n) - 1)) (store_bytes_Z E C x n v)) := by
  constructor
  · intro state ⟨⟨⟨⟨hx, _, hi⟩, ha⟩, hlo, hhi⟩, hs⟩
    exact ⟨⟨⟨hx, hi, ha⟩, hlo, by omega⟩, hs⟩
  · intro state ⟨⟨⟨hx, hi, ha⟩, hlo, hhi⟩, hs⟩
    exact ⟨⟨⟨⟨hx, Int.ofNat_zero_le n, hi⟩, ha⟩, hlo, by omega⟩, hs⟩

theorem undef_store_int_expand (A : CArchSig) (C : SeparationLogicSig) (n : Nat) (align x : Int) :
    C.logic_equiv (undef_store_integer A C n align x)
      (C.andp (C.coq_prop (0 ≤ x ∧ x + Int.ofNat n - 1 ≤ A.addr_max_unsigned ∧ A.aligned align x))
        (undef_store_bytes C x n)) := by
  constructor
  · intro state ⟨⟨⟨hx, _, hi⟩, ha⟩, hs⟩; exact ⟨⟨hx, hi, ha⟩, hs⟩
  · intro state ⟨⟨hx, hi, ha⟩, hs⟩; exact ⟨⟨⟨hx, Int.ofNat_zero_le n, hi⟩, ha⟩, hs⟩

theorem store_bytes_Z_2_unfold (E : CEndianSig) (C : SeparationLogicSig) (a v : Int) :
    C.logic_equiv (store_bytes_Z E C a 2 v) (store_2byte E C a v) :=
  let h := store_2byte_equiv_store_n_bytes_Z Arch32 E C a v
  ⟨h.2, h.1⟩

theorem store_bytes_Z_4_unfold (E : CEndianSig) (C : SeparationLogicSig) (a v : Int) :
    C.logic_equiv (store_bytes_Z E C a 4 v) (store_4byte E C a v) :=
  let h := store_4byte_equiv_store_n_bytes_Z Arch32 E C a v
  ⟨h.2, h.1⟩

theorem store_bytes_Z_8_unfold (E : CEndianSig) (C : SeparationLogicSig) (a v : Int) :
    C.logic_equiv (store_bytes_Z E C a 8 v) (store_8byte E C a v) :=
  let h := store_8byte_equiv_store_n_bytes_Z Arch32 E C a v
  ⟨h.2, h.1⟩

theorem undef_store_bytes_one_eq (C : SeparationLogicSig) (x : Int) :
    undef_store_bytes C x 1 = undef_store_byte C x :=
  storage_equiv_eq C (C.toContext.logic_equiv_sepcon_emp _)

theorem undef_store_bytes_four_eq (C : SeparationLogicSig) (x : Int) :
    undef_store_bytes C x 4 = store_4byte_noninit C x := by
  have he (P : C.expr) : C.sepcon P C.emp = P := storage_equiv_eq C (C.toContext.logic_equiv_sepcon_emp P)
  simp only [undef_store_bytes, store_bytes_noninit, store_4byte_noninit, Int.add_assoc, he]
  rfl

theorem undef_store_bytes_eight_eq (C : SeparationLogicSig) (x : Int) :
    undef_store_bytes C x 8 = store_8byte_noninit C x := by
  have he (P : C.expr) : C.sepcon P C.emp = P := storage_equiv_eq C (C.toContext.logic_equiv_sepcon_emp P)
  simp only [undef_store_bytes, store_bytes_noninit, store_8byte_noninit, Int.add_assoc, he]
  rfl

private theorem undef_bytes_as_forward (A : CArchSig) (C : SeparationLogicSig)
    (n : Nat) (align x : Int) (bytes : Vector Int n) (ho : valid_object A x (Int.ofNat n) align) :
    C.derivable1 (undef_store_bytes C x n)
      (store_bytes_as C (fun y _ => undef_store_char A C y) x n bytes) := by
  induction n generalizing x align with
  | zero => exact fun _ h => h
  | succ n ih =>
    obtain ⟨hh, ht⟩ := valid_object_byte_parts A n align x ho
    apply C.toContext.derivable1_sepcon_mono _ _ _ _ ?_ (ih 1 (x + 1) _ ht)
    intro state hs
    exact ⟨hh, C.toContext.derivable1_sepcon_emp_r _ state hs⟩

private theorem undef_bytes_as_backward (A : CArchSig) (C : SeparationLogicSig)
    (n : Nat) (x : Int) (bytes : Vector Int n) :
    C.derivable1 (store_bytes_as C (fun y _ => undef_store_char A C y) x n bytes) (undef_store_bytes C x n) := by
  induction n generalizing x with
  | zero => exact fun _ h => h
  | succ n ih =>
    apply C.toContext.derivable1_sepcon_mono _ _ _ _ ?_ (ih (x + 1) _)
    intro state hs
    exact C.toContext.derivable1_sepcon_emp_l _ state hs.2

theorem undef_store_integer_as_chars (A : CArchSig) (C : SeparationLogicSig)
    (n : Nat) (align x : Int) (bytes : Vector Int n) (hn : 0 < n) :
    C.logic_equiv (undef_store_integer A C n align x)
      (C.andp (C.coq_prop (A.aligned align x)) (store_bytes_as C (fun y _ => undef_store_char A C y) x n bytes)) := by
  constructor
  · intro state h
    exact ⟨h.1.2, undef_bytes_as_forward A C n align x bytes h.1 state h.2⟩
  · intro state h
    have hb := store_bytes_as_bounds A C (fun y _ => undef_store_char A C y) n x bytes hn
      (fun _ _ _ h => h.1) state h.2
    exact ⟨⟨⟨hb.1, Int.ofNat_zero_le n, hb.2⟩, h.1⟩, undef_bytes_as_backward A C n x bytes state h.2⟩


end SimpleC.SL.StoreAux.StoreLibSig
