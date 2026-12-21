import SimpleC.SL.CommonAssertion

namespace CommonAssertionArchTests

open SimpleC.SL.CArch
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open Unifysl.LogicGenerator.demo932
open scoped SimpleC.SL.SAC

def TestRules : SeparationLogicSig where
  toContext := Facade.Smoke.Ctx
  mstore := fun _ _ _ => False
  mstore_noninit := fun _ _ => False
  mstore_mstore_noninit := by
    intro _ _ _ h
    exact False.elim h
  mstore_eqm := by
    intro _ _ _ _ state h
    exact False.elim h
  dup_mstore_noninit := by
    intro _ state h
    rcases h with ⟨_, _, _, hFalse, _⟩
    exact False.elim hFalse

local instance : SacContext := ⟨TestRules⟩

#check DerivedPredSig.canonical
#check DerivedPredSig.addr_max_unsigned
#check DerivedPredSig.ptr_size
#check DerivedPredSig.ptr_align
#check DerivedPredSig.ptr_size_Z
#check DerivedPredSig.ptr_width_Z
#check DerivedPredSig.aligned
#check DerivedPredSig.valid_addr_range
#check DerivedPredSig.valid_object
#check DerivedPredSig.valid_ptr_value
#check DerivedPredSig.merge_n_bytes
#check DerivedPredSig.store_ptr
#check DerivedPredSig.undef_store_ptr

example : BigEndian.merge_int 1 2 3 4 16909060 := by
  unfold BigEndian.merge_int Z.modulo Z.pow
  native_decide

example : LittleEndian.merge_int 1 2 3 4 67305985 := by
  unfold LittleEndian.merge_int Z.modulo Z.pow
  native_decide

example : ¬BigEndian.merge_int 1 2 3 4 67305985 := by
  unfold BigEndian.merge_int Z.modulo Z.pow
  native_decide

example : ¬LittleEndian.merge_int 1 2 3 4 16909060 := by
  unfold LittleEndian.merge_int Z.modulo Z.pow
  native_decide

section Arch32Big

local instance : SacArchContext := ⟨Arch32⟩
local instance : SacEndianContext := ⟨BigEndian⟩

example (x value : Int) :
    (x # PTR |-> value) = store_ptr Arch32 BigEndian TestRules x value := rfl

example (x value : Int) :
    poly_store Arch32 BigEndian TestRules FET_ptr x value =
      store_ptr Arch32 BigEndian TestRules x value := by
  simp [poly_store]

example (x value : Int) :
    typed_poly_store Arch32 BigEndian TestRules FET_ptr x
        (by simpa [front_end_type_value] using value) =
      store_ptr Arch32 BigEndian TestRules x value := by
  simp [typed_poly_store, front_end_type_value]

example (x value : Int) :
    poly_store Arch32 BigEndian TestRules FET_int x value =
      store_int Arch32 BigEndian TestRules x value := by
  simp [poly_store]

example (x value : Int) :
    store_int Arch32 BigEndian TestRules x value =
      TestRules.andp
        (TestRules.coq_prop
          (valid_object Arch32 x 4 4 ∧ valid_signed_value 4 value))
        (store_bytes_Z BigEndian TestRules x 4 value) := rfl

example (x value : Int) :
    store_ptr Arch32 BigEndian TestRules x value =
      TestRules.andp
        (TestRules.coq_prop
          (valid_object Arch32 x 4 4 ∧ valid_ptr_value Arch32 value))
        (store_bytes_Z BigEndian TestRules x 4 value) := rfl

example (x value : Int) (P : TestRules.expr)
    (hGuard : valid_object Arch32 x 4 4 ∧ valid_ptr_value Arch32 value)
    (hRule : store_ptr Arch32 BigEndian TestRules x value |-- P) :
    store_bytes_Z BigEndian TestRules x 4 value |-- P := by
  sep_apply hRule
  simpl_auto

example (x value : Int)
    (hGuard : valid_object Arch32 x 4 4 ∧ valid_ptr_value Arch32 value) :
    store_bytes_Z BigEndian TestRules x 4 value |--
      store_ptr Arch32 BigEndian TestRules x value := by
  entailer!

end Arch32Big

section Arch32Little

local instance : SacArchContext := ⟨Arch32⟩
local instance : SacEndianContext := ⟨LittleEndian⟩

example (x value : Int) :
    (x # PTR |-> value) = store_ptr Arch32 LittleEndian TestRules x value := rfl

example (x value : Int) :
    poly_store Arch32 LittleEndian TestRules FET_ptr x value =
      store_ptr Arch32 LittleEndian TestRules x value := by
  simp [poly_store]

example (x value : Int) :
    typed_poly_store Arch32 LittleEndian TestRules FET_ptr x
        (by simpa [front_end_type_value] using value) =
      store_ptr Arch32 LittleEndian TestRules x value := by
  simp [typed_poly_store, front_end_type_value]

example (x value : Int) :
    poly_store Arch32 LittleEndian TestRules FET_int x value =
      store_int Arch32 LittleEndian TestRules x value := by
  simp [poly_store]

example (x value : Int) :
    store_int Arch32 LittleEndian TestRules x value =
      TestRules.andp
        (TestRules.coq_prop
          (valid_object Arch32 x 4 4 ∧ valid_signed_value 4 value))
        (store_bytes_Z LittleEndian TestRules x 4 value) := rfl

example (x value : Int) :
    store_ptr Arch32 LittleEndian TestRules x value =
      TestRules.andp
        (TestRules.coq_prop
          (valid_object Arch32 x 4 4 ∧ valid_ptr_value Arch32 value))
        (store_bytes_Z LittleEndian TestRules x 4 value) := rfl

example (x value : Int) (P : TestRules.expr)
    (hGuard : valid_object Arch32 x 4 4 ∧ valid_ptr_value Arch32 value)
    (hRule : store_ptr Arch32 LittleEndian TestRules x value |-- P) :
    store_bytes_Z LittleEndian TestRules x 4 value |-- P := by
  sep_apply hRule
  simpl_auto

end Arch32Little

section Arch64Big

local instance : SacArchContext := ⟨Arch64⟩
local instance : SacEndianContext := ⟨BigEndian⟩

example (x value : Int) :
    (x # PTR |-> value) = store_ptr Arch64 BigEndian TestRules x value := rfl

example (x value : Int) :
    poly_store Arch64 BigEndian TestRules FET_ptr x value =
      store_ptr Arch64 BigEndian TestRules x value := by
  simp [poly_store]

example (x value : Int) :
    typed_poly_store Arch64 BigEndian TestRules FET_ptr x
        (by simpa [front_end_type_value] using value) =
      store_ptr Arch64 BigEndian TestRules x value := by
  simp [typed_poly_store, front_end_type_value]

example (x value : Int) :
    poly_store Arch64 BigEndian TestRules FET_int x value =
      store_int Arch64 BigEndian TestRules x value := by
  simp [poly_store]

example (x value : Int) :
    store_int Arch64 BigEndian TestRules x value =
      TestRules.andp
        (TestRules.coq_prop
          (valid_object Arch64 x 4 4 ∧ valid_signed_value 4 value))
        (store_bytes_Z BigEndian TestRules x 4 value) := rfl

example (x value : Int) :
    store_ptr Arch64 BigEndian TestRules x value =
      TestRules.andp
        (TestRules.coq_prop
          (valid_object Arch64 x 8 8 ∧ valid_ptr_value Arch64 value))
        (store_bytes_Z BigEndian TestRules x 8 value) := rfl

example (x value : Int) (P : TestRules.expr)
    (hGuard : valid_object Arch64 x 8 8 ∧ valid_ptr_value Arch64 value)
    (hRule : store_ptr Arch64 BigEndian TestRules x value |-- P) :
    store_bytes_Z BigEndian TestRules x 8 value |-- P := by
  sep_apply hRule
  simpl_auto

end Arch64Big

section Arch64Little

local instance : SacArchContext := ⟨Arch64⟩
local instance : SacEndianContext := ⟨LittleEndian⟩

example (x value : Int) :
    (x # PTR |-> value) = store_ptr Arch64 LittleEndian TestRules x value := rfl

example (x value : Int) :
    poly_store Arch64 LittleEndian TestRules FET_ptr x value =
      store_ptr Arch64 LittleEndian TestRules x value := by
  simp [poly_store]

example (x value : Int) :
    typed_poly_store Arch64 LittleEndian TestRules FET_ptr x
        (by simpa [front_end_type_value] using value) =
      store_ptr Arch64 LittleEndian TestRules x value := by
  simp [typed_poly_store, front_end_type_value]

example (x value : Int) :
    poly_store Arch64 LittleEndian TestRules FET_int x value =
      store_int Arch64 LittleEndian TestRules x value := by
  simp [poly_store]

example (x value : Int) :
    store_int Arch64 LittleEndian TestRules x value =
      TestRules.andp
        (TestRules.coq_prop
          (valid_object Arch64 x 4 4 ∧ valid_signed_value 4 value))
        (store_bytes_Z LittleEndian TestRules x 4 value) := rfl

example (x value : Int) :
    store_ptr Arch64 LittleEndian TestRules x value =
      TestRules.andp
        (TestRules.coq_prop
          (valid_object Arch64 x 8 8 ∧ valid_ptr_value Arch64 value))
        (store_bytes_Z LittleEndian TestRules x 8 value) := rfl

example (x value : Int) (P : TestRules.expr)
    (hGuard : valid_object Arch64 x 8 8 ∧ valid_ptr_value Arch64 value)
    (hRule : store_ptr Arch64 LittleEndian TestRules x value |-- P) :
    store_bytes_Z LittleEndian TestRules x 8 value |-- P := by
  sep_apply hRule
  simpl_auto

example (xi vi xp vp : Int) (P : TestRules.expr)
    (hInt : valid_object Arch64 xi 4 4 ∧ valid_signed_value 4 vi)
    (hPtr : valid_object Arch64 xp 8 8 ∧ valid_ptr_value Arch64 vp)
    (hRule :
      store_int Arch64 LittleEndian TestRules xi vi **
          store_ptr Arch64 LittleEndian TestRules xp vp |-- P) :
    store_bytes_Z LittleEndian TestRules xi 4 vi **
        store_bytes_Z LittleEndian TestRules xp 8 vp |-- P := by
  sep_apply hRule
  simpl_auto

example (x : Int) (Q : Int -> TestRules.expr)
    (h : ∀ value, store_ptr Arch64 LittleEndian TestRules x value |-- Q value) :
    TestRules.exp Int (fun value => store_ptr Arch64 LittleEndian TestRules x value) |--
      TestRules.exp Int Q := by
  rel_rw [h]
  exact TestRules.toContext.derivable1_refl _

end Arch64Little

-- Generic architectures are not restricted to the two common machine widths.
-- Optimized 4/8-byte stores and other widths have one byte-level semantics.
def Arch128 : CArchSig :=
  { Arch64 with
    ptr_size := 16
    ptr_size_pos := by decide
    addr_max_unsigned_fits_ptr := by
      change (18446744073709551615 : Int) < 2 ^ (128 : Nat)
      norm_num }

-- The generic signature also admits sub-word pointers and byte alignment,
-- exactly as the Rocq architecture interface does.
def Arch8 : CArchSig where
  ptr_size := 1
  ptr_align := 1
  addr_max_unsigned := 255
  ptr_size_pos := by decide
  ptr_align_power_two := ⟨0, rfl⟩
  addr_max_unsigned_nonneg := by decide
  addr_max_unsigned_fits_ptr := by decide

example (Endian : CEndianSig) (R : SeparationLogicSig) (x value : Int) :
    store_ptr Arch8 Endian R x value =
      R.andp (R.coq_prop (isvalidptr Arch8 x ∧ valid_ptr_value Arch8 value))
        (store_bytes_Z Endian R x 1 value) :=
  store_ptr_bytes_Z Arch8 Endian R x value

example (Endian : CEndianSig) (R : SeparationLogicSig) (x value : Int) :
    store_ptr Arch128 Endian R x value =
      R.andp (R.coq_prop (isvalidptr Arch128 x ∧ valid_ptr_value Arch128 value))
        (store_bytes_Z Endian R x 16 value) :=
  store_ptr_bytes_Z Arch128 Endian R x value

example (R : SeparationLogicSig) (x : Int) :
    undef_store_ptr Arch128 R x =
      R.andp (R.coq_prop (isvalidptr Arch128 x)) (store_bytes_noninit R x 16) :=
  undef_store_ptr_bytes Arch128 R x

#print axioms store_ptr_bytes_Z
#print axioms undef_store_ptr_bytes

example (Arch : CArchSig) (h : Arch.ptr_size = 4) :
    DerivedPredSig.ptr_size Arch = 4 := by
  unfold_arch
  exact h

example (Arch : CArchSig) (h : Arch.ptr_size = 4) :
    DerivedPredSig.ptr_size Arch = 4 := by
  fold_arch
  exact h

example : DerivedPredSig.ptr_width_Z Arch64 = 64 := by
  solve_arch

example (q n : Int) (hq : q <= 0) (hn : 0 <= n) : q * n <= 0 := by
  fail_if_success simpl_auto_with (omega)
  simpl_auto_with (nia)

example (A B : Prop) (hAB : A -> B) (hA : A) : B := by
  simpl_auto_with (omega)

structure AutoReflexiveRel (x y : Nat) : Prop where
  eq : x = y

local instance : AUXLib.Equivalence AutoReflexiveRel where
  refl _ := ⟨rfl⟩
  symm _ _ h := ⟨h.eq.symm⟩
  trans _ _ _ hxy hyz := ⟨hxy.eq.trans hyz.eq⟩

example (x : Nat) : AutoReflexiveRel x x := by
  simpl_auto_with (omega)

-- Coq's `simpl_entail_with` only decomposes conjunctions.  In particular it
-- must not commit to the first constructor of an unrelated inductive target.
example (A : Prop) : A ∨ ¬A := by
  simpl_entail_with (omega)
  exact Classical.em A

example (A : Prop) : A ∨ ¬A := by
  simpl_entail
  exact Classical.em A

example (q n : Int) (hq : q <= 0) (hn : 0 <= n) :
    q * n <= 0 ∧ q * (n + 1) <= 0 := by
  simpl_entail_with (nia)

example (q n : Int) (hq : q <= 0) (hn : 0 <= n) (P : TestRules.expr) :
    P |-- “ q * n <= 0 ” := by
  entailer_with (nia)

def CustomPreProcessGoal : Prop :=
  ∀ (q n : Int), q <= 0 -> 0 <= n ->
    ∀ P : TestRules.expr, P |-- “ q * n <= 0 ”

example : CustomPreProcessGoal := by
  LLM_pre_process (nia)

example : CustomPreProcessGoal := by
  LLM_pre_process_tac (nia)

example (P Q : TestRules.expr) (h : P |-- Q) : P |-- Q := by
  Goal_apply_finish h

example (P Q R : TestRules.expr) (h : P |-- Q) : P ** R |-- Q ** R := by
  Goal_apply_finish h

-- `Goal_apply` is transactional: a partial sep_apply result is a failure and
-- the original goal is restored.  `Goal_apply_finish` accepts the same partial
-- application and then runs the source `entailer!` cleanup pipeline.
example (P Q R S : TestRules.expr) (_h : P |-- Q)
    (hGoal : P ** R |-- Q ** S) : P ** R |-- Q ** S := by
  fail_if_success Goal_apply _h
  exact hGoal

example (P Q R S : TestRules.expr) (h : P |-- Q) (hRS : R |-- S) :
    P ** R |-- Q ** S := by
  Goal_apply_finish h

#print axioms DerivedPredSig.store_ptr

end CommonAssertionArchTests

namespace CommonAssertionGenericContracts
open SimpleC.SL.CArch SimpleC.SL.CommonAssertion SimpleC.SL.CommonAssertion.DerivedPredSig
private def Arch24 : CArchSig where
  ptr_size := 3
  ptr_align := 2
  addr_max_unsigned := 65535
  ptr_size_pos := by decide
  ptr_align_power_two := ⟨1, rfl⟩
  addr_max_unsigned_nonneg := by decide
  addr_max_unsigned_fits_ptr := by decide

example (C : SeparationLogicSig) (E : CEndianSig) (x v : Int) :
    store_ptr Arch24 E C x v = C.andp
      (C.coq_prop (valid_object Arch24 x 3 2 ∧ valid_ptr_value Arch24 v))
      (store_bytes_Z E C x 3 v) := rfl

example (v : Int) : ¬valid_signed_value 0 v := by
  change ¬((0 : Int) ≤ v ∧ v < 0)
  omega
example (v : Int) : valid_unsigned_value 0 v ↔ v = 0 := by
  change (0 ≤ v ∧ v < 1) ↔ v = 0
  omega

example (C : SeparationLogicSig) (P Q R : C.expr) :
    C.derivable1 (C.iter_sepcon [P, Q, R]) (C.sepcon Q (C.iter_sepcon [P, R])) :=
  C.iter_sepcon_split_remove_nth 1 [P, Q, R] C.emp (by simp)

example (C : SeparationLogicSig) (P Q R S : C.expr) :
    C.derivable1 (C.sepcon S (C.iter_sepcon [P, R])) (C.iter_sepcon [P, S, R]) :=
  C.iter_sepcon_merge_remove_Znth 1 [P, Q, R] S (by change (0 : Int) ≤ 1 ∧ 1 < 3; omega)
-- Both spellings of an uninitialized byte region retain their byte-count
-- identity while concrete pointer widths can reduce inside that argument.
example (C : SeparationLogicSig) (x : Int) :
    C.derivable1
      (undef_store_bytes C x Arch32.ptr_size_Z.toNat)
      (store_bytes_noninit C x 4) := by
  letI : SacContext := ⟨C⟩
  cancel

example (C : SeparationLogicSig) (x : Int) :
    C.derivable1 (store_bytes_noninit C x 4)
      (undef_store_bytes C x Arch32.ptr_size_Z.toNat) := by
  letI : SacContext := ⟨C⟩
  cancel

end CommonAssertionGenericContracts
