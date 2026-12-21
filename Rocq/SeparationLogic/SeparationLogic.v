From Stdlib Require Import ZArith Bool List Psatz String Permutation.
From Corelib Require Import RelationClasses Morphisms.

From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From compcert.lib Require Export Integers.

From SimpleC.SL Require Import Mem.
From SimpleC.SL Require Export IntLib FloatLib StoreAux.
From SimpleC.SL.PredModule Require Export
  ArrayLib Array2Lib Array3Lib PtrArray2Lib MapLib StringLib.
From AUXLib Require Export Defaults ListLib.
From SimpleC.SL Require Export CommonAssertion.
From SimpleC.SL Require Assertion ConAssertion FunAssertion CriticalSTS.

Require Import Logic.LogicGenerator.demo932.Interface.

Local Open Scope Z_scope.
Local Open Scope sets.

Module MakeCStoreRules32 <: SeparationLogicSig.
  Include Assertion.SL.
  Include DerivedPredSig Arch32 BigEndian.
  Include StoreLibSig Arch32 BigEndian.
  Local Open Scope sac_scope.

  Lemma ptr_size_eq_4 : ptr_size = 4%nat.
  Proof. solve_arch. Qed.

  Lemma ptr_size_Z_eq_4 : ptr_size_Z = 4.
  Proof. solve_arch. Qed.

  Lemma addr_max_unsigned_eq_int : addr_max_unsigned = Int.max_unsigned.
  Proof. solve_arch. Qed.

  Lemma undef_store_ptr_align4_32 : forall x,
    x # Ptr |->_ |-- store_align4_n 1.
  Proof.
    intros.
    apply undef_store_ptr_align4.
    - change (4 = 4); reflexivity.
    - exists 1; reflexivity.
  Qed.

  Lemma store_ptr_align4_32 : forall x v,
    x # Ptr |-> v |-- store_align4_n 1.
  Proof.
    intros.
    apply store_ptr_align4.
    - change (4 = 4); reflexivity.
    - exists 1; reflexivity.
  Qed.

  Lemma store_ptr_store_uint_32 : forall x v,
    x # Ptr |-> v |-- x # UInt |-> v.
  Proof.
    intros.
    apply store_ptr_store_uint.
    - change (4 = 4); reflexivity.
    - exists 1; reflexivity.
  Qed.
End MakeCStoreRules32.

(* Use the same model constant as generated ProgramArch facts. Including
   a rules functor also copies its model, which computes identically but
   can prevent rewriting dependent layout expressions. *)
Module MakeCRules32 <: SeparationLogicSig.
  Include MakeCStoreRules32.
  Include ArrayLibSig Arch32 BigEndian.
  Include Array2LibSig Arch32 BigEndian.
  Include Array3LibSig Arch32 BigEndian.
  Include PtrArray2LibSig Arch32 BigEndian.
  Include MapLibSig Arch32 BigEndian.
  Include StringLibSig Arch32 BigEndian.
  #[export] Existing Instance Arch32.pointer_model | 0.
End MakeCRules32.

Module CRules32 := MakeCRules32.

Module CRules := CRules32.

Module MakeCStoreRules64 <: SeparationLogicSig.
  Include Assertion.SL.
  Include DerivedPredSig Arch64 BigEndian.
  Include StoreLibSig Arch64 BigEndian.
  Local Open Scope sac_scope.

  Lemma ptr_size_eq_8 : ptr_size = 8%nat.
  Proof. solve_arch. Qed.

  Lemma ptr_size_Z_eq_8 : ptr_size_Z = 8.
  Proof. solve_arch. Qed.

  Lemma addr_max_unsigned_eq_int64 : addr_max_unsigned = Int64.max_unsigned.
  Proof. solve_arch. Qed.

  Lemma undef_store_ptr_undef_store_uint64_64 : forall x,
    x # Ptr |->_ |-- x # UInt64 |->_.
  Proof.
    intros.
    apply undef_store_ptr_undef_store_uint64.
    - change (8 = 8); reflexivity.
    - exists 2; reflexivity.
  Qed.

  Lemma undef_store_ptr_align4_64 : forall x,
    x # Ptr |->_ |-- store_align4_n 2.
  Proof.
    intros.
    eapply derivable1_trans.
    - apply undef_store_ptr_undef_store_uint64_64.
    - apply undef_store_uint64_align4.
  Qed.

  Lemma store_ptr_align4_64 : forall x v,
    x # Ptr |-> v |-- store_align4_n 2.
  Proof.
    intros.
    sep_apply store_ptr_undef_store_ptr.
    sep_apply undef_store_ptr_align4_64.
    entailer!.
  Qed.

  Lemma store_ptr_store_uint64_64 : forall x v,
    x # Ptr |-> v |-- x # UInt64 |-> v.
  Proof.
    intros.
    apply store_ptr_store_uint64.
    - change (8 = 8); reflexivity.
    - exists 2; reflexivity.
  Qed.
End MakeCStoreRules64.

Module MakeCRules64 <: SeparationLogicSig.
  Include MakeCStoreRules64.
  Include ArrayLibSig Arch64 BigEndian.
  Include Array2LibSig Arch64 BigEndian.
  Include Array3LibSig Arch64 BigEndian.
  Include PtrArray2LibSig Arch64 BigEndian.
  Include MapLibSig Arch64 BigEndian.
  Include StringLibSig Arch64 BigEndian.
  #[export] Existing Instance Arch64.pointer_model | 0.
End MakeCRules64.

Module CRules64 := MakeCRules64.

Module MakeNaiveCStoreRules32
  <: SeparationLogicSig.
  Include FunAssertion.SL.
  Export SimpleCtypeNotations.
  Export CNotation.
  Include DerivedPredSig Arch32 BigEndian.
  Include StoreLibSig Arch32 BigEndian.
  Local Open Scope sac_scope.

  Lemma ptr_size_eq_4 : ptr_size = 4%nat.
  Proof. solve_arch. Qed.

  Lemma ptr_size_Z_eq_4 : ptr_size_Z = 4.
  Proof. solve_arch. Qed.

  Lemma addr_max_unsigned_eq_int : addr_max_unsigned = Int.max_unsigned.
  Proof. solve_arch. Qed.

  Lemma undef_store_ptr_align4_32 : forall x,
    x # Ptr |->_ |-- store_align4_n 1.
  Proof.
    intros.
    apply undef_store_ptr_align4.
    - change (4 = 4); reflexivity.
    - exists 1; reflexivity.
  Qed.

  Lemma store_ptr_align4_32 : forall x v,
    x # Ptr |-> v |-- store_align4_n 1.
  Proof.
    intros.
    apply store_ptr_align4.
    - change (4 = 4); reflexivity.
    - exists 1; reflexivity.
  Qed.

  Lemma store_ptr_store_uint_32 : forall x v,
    x # Ptr |-> v |-- x # UInt |-> v.
  Proof.
    intros.
    apply store_ptr_store_uint.
    - change (4 = 4); reflexivity.
    - exists 1; reflexivity.
  Qed.
End MakeNaiveCStoreRules32.

Module MakeNaiveCRules32
  <: SeparationLogicSig.
  Include MakeNaiveCStoreRules32.
  Include ArrayLibSig Arch32 BigEndian.
  Include Array2LibSig Arch32 BigEndian.
  Include Array3LibSig Arch32 BigEndian.
  Include PtrArray2LibSig Arch32 BigEndian.
  Include MapLibSig Arch32 BigEndian.
  Include StringLibSig Arch32 BigEndian.
  Export CNotation.
  #[export] Existing Instance Arch32.pointer_model | 0.
End MakeNaiveCRules32.

Module naive_C_Rules32 := MakeNaiveCRules32.

Module naive_C_Rules := naive_C_Rules32.

#[export] Existing Instance naive_C_Rules.CEnvInstance | 1000.

Module MakeNaiveCStoreRules64
  <: SeparationLogicSig.
  Include FunAssertion.SL.
  Export SimpleCtypeNotations.
  Export CNotation.
  Include DerivedPredSig Arch64 BigEndian.
  Include StoreLibSig Arch64 BigEndian.
  Local Open Scope sac_scope.

  Lemma ptr_size_eq_8 : ptr_size = 8%nat.
  Proof. solve_arch. Qed.

  Lemma ptr_size_Z_eq_8 : ptr_size_Z = 8.
  Proof. solve_arch. Qed.

  Lemma addr_max_unsigned_eq_int64 : addr_max_unsigned = Int64.max_unsigned.
  Proof. solve_arch. Qed.

  Lemma undef_store_ptr_undef_store_uint64_64 : forall x,
    x # Ptr |->_ |-- x # UInt64 |->_.
  Proof.
    intros.
    apply undef_store_ptr_undef_store_uint64.
    - change (8 = 8); reflexivity.
    - exists 2; reflexivity.
  Qed.

  Lemma undef_store_ptr_align4_64 : forall x,
    x # Ptr |->_ |-- store_align4_n 2.
  Proof.
    intros.
    eapply derivable1_trans.
    - apply undef_store_ptr_undef_store_uint64_64.
    - apply undef_store_uint64_align4.
  Qed.

  Lemma store_ptr_align4_64 : forall x v,
    x # Ptr |-> v |-- store_align4_n 2.
  Proof.
    intros.
    sep_apply store_ptr_undef_store_ptr.
    sep_apply undef_store_ptr_align4_64.
    entailer!.
  Qed.

  Lemma store_ptr_store_uint64_64 : forall x v,
    x # Ptr |-> v |-- x # UInt64 |-> v.
  Proof.
    intros.
    apply store_ptr_store_uint64.
    - change (8 = 8); reflexivity.
    - exists 2; reflexivity.
  Qed.
End MakeNaiveCStoreRules64.

Module MakeNaiveCRules64
  <: SeparationLogicSig.
  Include MakeNaiveCStoreRules64.
  Include ArrayLibSig Arch64 BigEndian.
  Include Array2LibSig Arch64 BigEndian.
  Include Array3LibSig Arch64 BigEndian.
  Include PtrArray2LibSig Arch64 BigEndian.
  Include MapLibSig Arch64 BigEndian.
  Include StringLibSig Arch64 BigEndian.
  Export CNotation.
  #[export] Existing Instance Arch64.pointer_model | 0.
End MakeNaiveCRules64.

Module naive_C_Rules64 := MakeNaiveCRules64.

Module MakeSNaiveCStoreRules32
  <: SeparationLogicSig.
  Include FunAssertion.SL.
  Export SimpleCtypeNotations.
  Export CNotation.
  Include DerivedPredSig Arch32 LittleEndian.
  Include StoreLibSig Arch32 LittleEndian.
  Local Open Scope sac_scope.

  Lemma ptr_size_eq_4 : ptr_size = 4%nat.
  Proof. solve_arch. Qed.

  Lemma ptr_size_Z_eq_4 : ptr_size_Z = 4.
  Proof. solve_arch. Qed.

  Lemma addr_max_unsigned_eq_int : addr_max_unsigned = Int.max_unsigned.
  Proof. solve_arch. Qed.

  Lemma undef_store_ptr_align4_32 : forall x,
    x # Ptr |->_ |-- store_align4_n 1.
  Proof.
    intros.
    apply undef_store_ptr_align4.
    - change (4 = 4); reflexivity.
    - exists 1; reflexivity.
  Qed.

  Lemma store_ptr_align4_32 : forall x v,
    x # Ptr |-> v |-- store_align4_n 1.
  Proof.
    intros.
    apply store_ptr_align4.
    - change (4 = 4); reflexivity.
    - exists 1; reflexivity.
  Qed.

  Lemma store_ptr_store_uint_32 : forall x v,
    x # Ptr |-> v |-- x # UInt |-> v.
  Proof.
    intros.
    apply store_ptr_store_uint.
    - change (4 = 4); reflexivity.
    - exists 1; reflexivity.
  Qed.
End MakeSNaiveCStoreRules32.

Module MakeSNaiveCRules32
  <: SeparationLogicSig.
  Include MakeSNaiveCStoreRules32.
  Include ArrayLibSig Arch32 LittleEndian.
  Include Array2LibSig Arch32 LittleEndian.
  Include Array3LibSig Arch32 LittleEndian.
  Include PtrArray2LibSig Arch32 LittleEndian.
  Include MapLibSig Arch32 LittleEndian.
  Include StringLibSig Arch32 LittleEndian.
  Export CNotation.
  #[export] Existing Instance Arch32.pointer_model | 0.
End MakeSNaiveCRules32.

Module Snaive_C_Rules32 := MakeSNaiveCRules32.

Module Snaive_C_Rules := Snaive_C_Rules32.

Module MakeSNaiveCStoreRules64
  <: SeparationLogicSig.
  Include FunAssertion.SL.
  Export SimpleCtypeNotations.
  Export CNotation.
  Include DerivedPredSig Arch64 LittleEndian.
  Include StoreLibSig Arch64 LittleEndian.
  Local Open Scope sac_scope.

  Lemma ptr_size_eq_8 : ptr_size = 8%nat.
  Proof. solve_arch. Qed.

  Lemma ptr_size_Z_eq_8 : ptr_size_Z = 8.
  Proof. solve_arch. Qed.

  Lemma addr_max_unsigned_eq_int64 : addr_max_unsigned = Int64.max_unsigned.
  Proof. solve_arch. Qed.

  Lemma undef_store_ptr_undef_store_uint64_64 : forall x,
    x # Ptr |->_ |-- x # UInt64 |->_.
  Proof.
    intros.
    apply undef_store_ptr_undef_store_uint64.
    - change (8 = 8); reflexivity.
    - exists 2; reflexivity.
  Qed.

  Lemma undef_store_ptr_align4_64 : forall x,
    x # Ptr |->_ |-- store_align4_n 2.
  Proof.
    intros.
    eapply derivable1_trans.
    - apply undef_store_ptr_undef_store_uint64_64.
    - apply undef_store_uint64_align4.
  Qed.

  Lemma store_ptr_align4_64 : forall x v,
    x # Ptr |-> v |-- store_align4_n 2.
  Proof.
    intros.
    sep_apply store_ptr_undef_store_ptr.
    sep_apply undef_store_ptr_align4_64.
    entailer!.
  Qed.

  Lemma store_ptr_store_uint64_64 : forall x v,
    x # Ptr |-> v |-- x # UInt64 |-> v.
  Proof.
    intros.
    apply store_ptr_store_uint64.
    - change (8 = 8); reflexivity.
    - exists 2; reflexivity.
  Qed.
End MakeSNaiveCStoreRules64.

Module MakeSNaiveCRules64
  <: SeparationLogicSig.
  Include MakeSNaiveCStoreRules64.
  Include ArrayLibSig Arch64 LittleEndian.
  Include Array2LibSig Arch64 LittleEndian.
  Include Array3LibSig Arch64 LittleEndian.
  Include PtrArray2LibSig Arch64 LittleEndian.
  Include MapLibSig Arch64 LittleEndian.
  Include StringLibSig Arch64 LittleEndian.
  Export CNotation.
  #[export] Existing Instance Arch64.pointer_model | 0.
End MakeSNaiveCRules64.

Module Snaive_C_Rules64 := MakeSNaiveCRules64.

Module naiver_C_Rules32 <: ConAssertion.CSL ConAssertion.STS_naive <: SeparationLogicSig.
  Include ConAssertion.STS_naive.
  Include ConAssertion.CSL.
  Include DerivedPredSig Arch32 BigEndian.
  Include StoreLibSig Arch32 BigEndian.
  Include ArrayLibSig Arch32 BigEndian.
  Include Array2LibSig Arch32 BigEndian.
  Include Array3LibSig Arch32 BigEndian.
  Include PtrArray2LibSig Arch32 BigEndian.
  Include MapLibSig Arch32 BigEndian.
  Include StringLibSig Arch32 BigEndian.

  Export SimpleCtypeNotations.
End naiver_C_Rules32.

Module naiver_C_Rules64 <: ConAssertion.CSL ConAssertion.STS_naive <: SeparationLogicSig.
  Include ConAssertion.STS_naive.
  Include ConAssertion.CSL.
  Include DerivedPredSig Arch64 BigEndian.
  Include StoreLibSig Arch64 BigEndian.
  Include ArrayLibSig Arch64 BigEndian.
  Include Array2LibSig Arch64 BigEndian.
  Include Array3LibSig Arch64 BigEndian.
  Include PtrArray2LibSig Arch64 BigEndian.
  Include MapLibSig Arch64 BigEndian.
  Include StringLibSig Arch64 BigEndian.

  Export SimpleCtypeNotations.
End naiver_C_Rules64.

Definition should_be_equal {A : Type} (x y : A) : Prop := True.

(* Keep the public layout projections visible after function-pointer C types,
   whose internal FieldDecl also has a projection named [field_type]. *)
Export CNotation.
