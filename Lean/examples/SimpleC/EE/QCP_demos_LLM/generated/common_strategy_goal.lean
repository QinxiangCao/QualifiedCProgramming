import SimpleC.SL.LeanPrinterPrelude

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.common_strategy_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance common_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private abbrev generatedRules : AggregateRules :=
  { toSeparationLogicSig := SacContext.rules,
    Arch := SacContext.arch, Endian := SacContext.endian }

private noncomputable abbrev generatedStoreString := generatedRules.store_string
private noncomputable abbrev generatedStoreStringLit := generatedRules.store_stringLit
private noncomputable abbrev charArray := naive_C_Rules.CharArray
private noncomputable abbrev charArray2 := naive_C_Rules.CharArray2
private noncomputable abbrev charArray3 := naive_C_Rules.CharArray3
private noncomputable abbrev charPtrArray2 := naive_C_Rules.CharPtrArray2
private noncomputable abbrev ucharArray := naive_C_Rules.UCharArray
private noncomputable abbrev ucharArray2 := naive_C_Rules.UCharArray2
private noncomputable abbrev ucharArray3 := naive_C_Rules.UCharArray3
private noncomputable abbrev ucharPtrArray2 := naive_C_Rules.UCharPtrArray2
private noncomputable abbrev shortArray := naive_C_Rules.ShortArray
private noncomputable abbrev shortArray2 := naive_C_Rules.ShortArray2
private noncomputable abbrev shortArray3 := naive_C_Rules.ShortArray3
private noncomputable abbrev shortPtrArray2 := naive_C_Rules.ShortPtrArray2
private noncomputable abbrev ushortArray := naive_C_Rules.UShortArray
private noncomputable abbrev ushortArray2 := naive_C_Rules.UShortArray2
private noncomputable abbrev ushortArray3 := naive_C_Rules.UShortArray3
private noncomputable abbrev ushortPtrArray2 := naive_C_Rules.UShortPtrArray2
private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev intArray2 := naive_C_Rules.IntArray2
private noncomputable abbrev intArray3 := naive_C_Rules.IntArray3
private noncomputable abbrev intPtrArray2 := naive_C_Rules.IntPtrArray2
private noncomputable abbrev uintArray := naive_C_Rules.UIntArray
private noncomputable abbrev uintArray2 := naive_C_Rules.UIntArray2
private noncomputable abbrev uintArray3 := naive_C_Rules.UIntArray3
private noncomputable abbrev uintPtrArray2 := naive_C_Rules.UIntPtrArray2
private noncomputable abbrev int64Array := naive_C_Rules.Int64Array
private noncomputable abbrev int64Array2 := naive_C_Rules.Int64Array2
private noncomputable abbrev int64Array3 := naive_C_Rules.Int64Array3
private noncomputable abbrev int64PtrArray2 := naive_C_Rules.Int64PtrArray2
private noncomputable abbrev uint64Array := naive_C_Rules.UInt64Array
private noncomputable abbrev uint64Array2 := naive_C_Rules.UInt64Array2
private noncomputable abbrev uint64Array3 := naive_C_Rules.UInt64Array3
private noncomputable abbrev uint64PtrArray2 := naive_C_Rules.UInt64PtrArray2
private noncomputable abbrev boolArray := naive_C_Rules.BoolArray
private noncomputable abbrev boolArray2 := naive_C_Rules.BoolArray2
private noncomputable abbrev boolArray3 := naive_C_Rules.BoolArray3
private noncomputable abbrev int128Array := naive_C_Rules.Int128Array
private noncomputable abbrev int128Array2 := naive_C_Rules.Int128Array2
private noncomputable abbrev int128Array3 := naive_C_Rules.Int128Array3
private noncomputable abbrev uint128Array := naive_C_Rules.UInt128Array
private noncomputable abbrev uint128Array2 := naive_C_Rules.UInt128Array2
private noncomputable abbrev uint128Array3 := naive_C_Rules.UInt128Array3
private noncomputable abbrev floatArray := naive_C_Rules.FloatArray
private noncomputable abbrev floatArray2 := naive_C_Rules.FloatArray2
private noncomputable abbrev floatArray3 := naive_C_Rules.FloatArray3
private noncomputable abbrev doubleArray := naive_C_Rules.DoubleArray
private noncomputable abbrev doubleArray2 := naive_C_Rules.DoubleArray2
private noncomputable abbrev doubleArray3 := naive_C_Rules.DoubleArray3
private noncomputable abbrev longDoubleArray := naive_C_Rules.LongDoubleArray
private noncomputable abbrev longDoubleArray2 := naive_C_Rules.LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := naive_C_Rules.LongDoubleArray3
private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray
private noncomputable abbrev ptrArray2 := naive_C_Rules.PtrArray2
private noncomputable abbrev ptrArray3 := naive_C_Rules.PtrArray3
private noncomputable abbrev ptrPtrArray2 := naive_C_Rules.PtrPtrArray2
private noncomputable abbrev store_string := naive_C_Rules.store_string

private noncomputable abbrev store_stringLit := naive_C_Rules.store_stringLit


noncomputable def common_strategy0 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (__builtin_A : Type) (x : __builtin_A),
    TT &&
    (“ (x = x) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy1 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL __builtin_A : Type, ALL x : __builtin_A, 
(
    TT &&
    emp) -* (
    TT &&
    (“ (x = x) ”) &&
    emp)
    )

noncomputable def common_strategy6 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (ty : front_end_type) (y : (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty)) (x : (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty)) (p : Int),
    TT &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p x))
    |--
    (
    TT &&
    (“ ((@should_be_equal (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty)) x y) ”) &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p x))
    ) ** (
(
    TT &&
    (“ (x = y) ”) &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p y))) -* (
    TT &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p y)))
    )

noncomputable def common_strategy19 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # INT |-> (x)))
    |--
    (
    TT &&
    (“ (x >= (INT_MIN)) ”) &&
    emp **
    ((p # INT |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy20 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # INT |-> (x)))
    |--
    (
    TT &&
    (“ (x <= (INT_MAX)) ”) &&
    emp **
    ((p # INT |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy21 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # UINT |-> (x)))
    |--
    (
    TT &&
    (“ (x >= (0 : Int)) ”) &&
    emp **
    ((p # UINT |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy22 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # UINT |-> (x)))
    |--
    (
    TT &&
    (“ (x <= (UINT_MAX)) ”) &&
    emp **
    ((p # UINT |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy36 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # INT64 |-> (x)))
    |--
    (
    TT &&
    (“ (x >= (INT64_MIN)) ”) &&
    emp **
    ((p # INT64 |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy37 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # INT64 |-> (x)))
    |--
    (
    TT &&
    (“ (x <= (INT64_MAX)) ”) &&
    emp **
    ((p # INT64 |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy38 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # UINT64 |-> (x)))
    |--
    (
    TT &&
    (“ (x >= (0 : Int)) ”) &&
    emp **
    ((p # UINT64 |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy39 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # UINT64 |-> (x)))
    |--
    (
    TT &&
    (“ (x <= (UINT64_MAX)) ”) &&
    emp **
    ((p # UINT64 |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy46 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # BOOL |-> (x)))
    |--
    (
    TT &&
    (“ (x >= (0 : Int)) ”) &&
    emp **
    ((p # BOOL |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy47 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # BOOL |-> (x)))
    |--
    (
    TT &&
    (“ (x <= (1 : Int)) ”) &&
    emp **
    ((p # BOOL |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy3 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL __builtin_A : Type, ALL y : __builtin_A, ALL x : __builtin_A, 
(
    TT &&
    (“ (x = y) ” || “ (y = x) ”) &&
    emp) -* (
    TT &&
    (“ (x = y) ” || “ (y = x) ”) &&
    emp)
    )

noncomputable def common_strategy15 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (ty : front_end_type) (ty1 : front_end_type) (x : (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty)) (y : (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty1)) (p : Int),
    TT &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p x)) **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty1 p y))
    |--
    (
    TT &&
    (“ (dup_data_at_error_prop SacContext.rules) ”) &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p x)) **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty1 p y))
    ) ** (
(
    TT &&
    emp **
    ((dup_data_at_error SacContext.rules p))) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy16 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (ty : front_end_type) (ty1 : front_end_type) (x : (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty)) (p : Int),
    TT &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p x)) **
    ((p # ty1 |->_))
    |--
    (
    TT &&
    (“ (dup_data_at_error_prop SacContext.rules) ”) &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p x)) **
    ((p # ty1 |->_))
    ) ** (
(
    TT &&
    emp **
    ((dup_data_at_error SacContext.rules p))) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy17 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (ty : front_end_type) (ty1 : front_end_type) (p : Int),
    TT &&
    emp **
    ((p # ty |->_)) **
    ((p # ty1 |->_))
    |--
    (
    TT &&
    (“ (dup_data_at_error_prop SacContext.rules) ”) &&
    emp **
    ((p # ty |->_)) **
    ((p # ty1 |->_))
    ) ** (
(
    TT &&
    emp **
    ((dup_data_at_error SacContext.rules p))) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy12 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (__builtin_A : Type) (b : __builtin_A) (a : __builtin_A),
    TT &&
    (“ ((@should_be_equal __builtin_A) a b) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy13 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL __builtin_A : Type, ALL b : __builtin_A, ALL a : __builtin_A, 
(
    TT &&
    emp) -* (
    TT &&
    (“ ((@should_be_equal __builtin_A) a b) ”) &&
    emp)
    )

noncomputable def common_strategy18 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    TT &&
  (“ (dup_data_at_error_prop SacContext.rules) ”) &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
(
  TT &&
  emp) -* (
  TT &&
  emp)
  )

noncomputable def common_strategy7 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (ty : front_end_type) (x : (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty)) (p : Int),
    TT &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p x))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p x)))
    )

noncomputable def common_strategy8 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (ty : front_end_type) (x : (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty)) (p : Int),
    TT &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p x))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL y : (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty), 
(
      TT &&
      (“ (x = y) ”) &&
      emp) -* (
      TT &&
      (“ (x = y) ”) &&
      emp **
      ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p y)))
      )

noncomputable def common_strategy9 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (ty : front_end_type) (x : (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty)) (p : Int),
    TT &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p x))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((p # ty |->_)))
    )

noncomputable def common_strategy10 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (ty : front_end_type) (p : Int),
    TT &&
    emp **
    ((p # ty |->_))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((p # ty |->_)))
    )

noncomputable def common_strategy11 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (ty : front_end_type) (q : Int) (p : Int) (x : (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty)),
    TT &&
    (“ (p = q) ” || “ (q = p) ”) &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p x))
    |--
    (
    TT &&
    (“ (p = q) ” || “ (q = p) ”) &&
    emp
    ) ** (
    ALL y : (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty), 
(
      TT &&
      (“ (x = y) ”) &&
      emp) -* (
      TT &&
      emp **
      ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty q y)))
      )

noncomputable def common_strategy23 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (n : Int),
    TT &&
    (“ (n > (0 : Int)) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
    ALL x : Int, 
(
      TT &&
      emp) -* (
      TT &&
      (“ ((unsigned_last_nbits x n) >= (0 : Int)) ”) &&
      emp)
      )

noncomputable def common_strategy14 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL ty : front_end_type, ALL x : (SimpleC.SL.CommonAssertion.DerivedPredSig.front_end_type_value ty), ALL p : Int, 
(
    TT &&
    emp **
    ((typed_poly_store SacContext.arch SacContext.endian SacContext.rules ty p x))) -* (
    TT &&
    emp **
    ((p # ty |->_)))
    )

structure common_Strategy_Correct [programVariables : CEnv] : Type where
  common_strategy0_correctness : common_strategy0 (programVariables := programVariables)
  common_strategy1_correctness : common_strategy1 (programVariables := programVariables)
  common_strategy6_correctness : common_strategy6 (programVariables := programVariables)
  common_strategy19_correctness : common_strategy19 (programVariables := programVariables)
  common_strategy20_correctness : common_strategy20 (programVariables := programVariables)
  common_strategy21_correctness : common_strategy21 (programVariables := programVariables)
  common_strategy22_correctness : common_strategy22 (programVariables := programVariables)
  common_strategy36_correctness : common_strategy36 (programVariables := programVariables)
  common_strategy37_correctness : common_strategy37 (programVariables := programVariables)
  common_strategy38_correctness : common_strategy38 (programVariables := programVariables)
  common_strategy39_correctness : common_strategy39 (programVariables := programVariables)
  common_strategy46_correctness : common_strategy46 (programVariables := programVariables)
  common_strategy47_correctness : common_strategy47 (programVariables := programVariables)
  common_strategy3_correctness : common_strategy3 (programVariables := programVariables)
  common_strategy15_correctness : common_strategy15 (programVariables := programVariables)
  common_strategy16_correctness : common_strategy16 (programVariables := programVariables)
  common_strategy17_correctness : common_strategy17 (programVariables := programVariables)
  common_strategy12_correctness : common_strategy12 (programVariables := programVariables)
  common_strategy13_correctness : common_strategy13 (programVariables := programVariables)
  common_strategy18_correctness : common_strategy18 (programVariables := programVariables)
  common_strategy7_correctness : common_strategy7 (programVariables := programVariables)
  common_strategy8_correctness : common_strategy8 (programVariables := programVariables)
  common_strategy9_correctness : common_strategy9 (programVariables := programVariables)
  common_strategy10_correctness : common_strategy10 (programVariables := programVariables)
  common_strategy11_correctness : common_strategy11 (programVariables := programVariables)
  common_strategy23_correctness : common_strategy23 (programVariables := programVariables)
  common_strategy14_correctness : common_strategy14 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.common_strategy_goal
