import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program
open CF00P082
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P082_1989E_distance_to_different_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))) ,
  ((( &( "W" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”
) ∨
(
forall (n : Int) (k : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))) ,
  ((( &( "W" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”
)

noncomputable def solver_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))) ,
  ((( &( "W" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))) ,
  ((( &( "W" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))) ,
  ((( &( "W" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= k)) (PreH5 : (k <= (Zmin (n) (10)))) ,
  ((( &( "pref" ) )) # Ptr |->_)
  ** (int64Array.full retval (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval))
  ** ((( &( "W" ) )) # Int |-> ((k + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= k)) (PreH5 : (k <= (Zmin (n) (10)))) ,
  ((( &( "pref" ) )) # Ptr |->_)
  ** (int64Array.full retval (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval))
  ** ((( &( "W" ) )) # Int |-> ((k + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))) ,
  ((( &( "dp" ) )) # Ptr |->_)
  ** ((( &( "W" ) )) # Int |-> ((k + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))) ,
  ((( &( "dp" ) )) # Ptr |->_)
  ** ((( &( "W" ) )) # Int |-> ((k + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.full retval_2 (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))
  ** ((( &( "pref" ) )) # Ptr |-> (retval_2))
  ** (int64Array.full retval (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval))
  ** ((( &( "W" ) )) # Int |-> ((k + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Znth (((i - 1) * W) + 1) pl (0 : Int)) + 1) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + 1) pl (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + 1) pl (0 : Int)) + 1)) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + 1) pl (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + 1) pl (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + 1) pl (0 : Int)) + 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + 1) pl (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) ((Z.rem ((Znth (((i - 1) * W) + 1) pl (0 : Int)) + 1) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) ((Z.rem ((Znth (((i - 1) * W) + 1) pl (0 : Int)) + 1) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : (P082InitState n k i dl pl)) (PreH12 : (P082SemanticInit n k i dl pl)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= (k + 1))) (PreH11 : (P082ColumnsState n k j dl pl)) (PreH12 : (P082SemanticColumns n k j dl pl)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH2 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : (k <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (W = (k + 1))) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) (PreH11 : ((0 : Int) <= ((n + 1) * W))) (PreH12 : (((n + 1) * W) <= UINT_MAX)) (PreH13 : (2 <= j)) (PreH14 : (j <= k)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082ColumnProgress n k j i dl pl)) (PreH18 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH2 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : (k <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (W = (k + 1))) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) (PreH11 : ((0 : Int) <= ((n + 1) * W))) (PreH12 : (((n + 1) * W) <= UINT_MAX)) (PreH13 : (2 <= j)) (PreH14 : (j <= k)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082ColumnProgress n k j i dl pl)) (PreH18 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH2 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : (k <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (W = (k + 1))) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) (PreH11 : ((0 : Int) <= ((n + 1) * W))) (PreH12 : (((n + 1) * W) <= UINT_MAX)) (PreH13 : (2 <= j)) (PreH14 : (j <= k)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082ColumnProgress n k j i dl pl)) (PreH18 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH2 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : (k <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (W = (k + 1))) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) (PreH11 : ((0 : Int) <= ((n + 1) * W))) (PreH12 : (((n + 1) * W) <= UINT_MAX)) (PreH13 : (2 <= j)) (PreH14 : (j <= k)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082ColumnProgress n k j i dl pl)) (PreH18 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH2 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : (k <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (W = (k + 1))) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) (PreH11 : ((0 : Int) <= ((n + 1) * W))) (PreH12 : (((n + 1) * W) <= UINT_MAX)) (PreH13 : (2 <= j)) (PreH14 : (j <= k)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082ColumnProgress n k j i dl pl)) (PreH18 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH2 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH7 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1))) (PreH22 : (P082ColumnProgress n k j i dl pl)) (PreH23 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH2 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH7 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1))) (PreH22 : (P082ColumnProgress n k j i dl pl)) (PreH23 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))) ”
)

noncomputable def solver_safety_wit_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH2 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH7 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1))) (PreH22 : (P082ColumnProgress n k j i dl pl)) (PreH23 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_27_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH2 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH7 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1))) (PreH22 : (P082ColumnProgress n k j i dl pl)) (PreH23 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH2 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH7 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1))) (PreH22 : (P082ColumnProgress n k j i dl pl)) (PreH23 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH2 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH7 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1))) (PreH22 : (P082ColumnProgress n k j i dl pl)) (PreH23 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 2)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH2 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH7 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1))) (PreH22 : (P082ColumnProgress n k j i dl pl)) (PreH23 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH2 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH7 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1))) (PreH22 : (P082ColumnProgress n k j i dl pl)) (PreH23 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))) ”
)

noncomputable def solver_safety_wit_32_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_32_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))) ”
)

noncomputable def solver_safety_wit_35_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_35_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (i < 3)) (PreH2 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH3 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH6 : (j <= INT_MAX)) (PreH7 : (j >= INT_MIN)) (PreH8 : (j = k)) (PreH9 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH10 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH12 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH13 : (i >= 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ False ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (i >= 3)) (PreH2 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH3 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH6 : (j <= INT_MAX)) (PreH7 : (j >= INT_MIN)) (PreH8 : (j = k)) (PreH9 : (i < 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH11 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH12 : (k <= INT_MAX)) (PreH13 : (k >= INT_MIN)) (PreH14 : (i <= n)) (PreH15 : (W = (k + 1))) (PreH16 : (2 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= (Zmin (n) (10)))) (PreH20 : ((0 : Int) <= ((n + 1) * W))) (PreH21 : (((n + 1) * W) <= UINT_MAX)) (PreH22 : (2 <= j)) (PreH23 : (j <= k)) (PreH24 : (1 <= i)) (PreH25 : (i <= (n + 1))) (PreH26 : (P082ColumnProgress n k j i dl pl)) (PreH27 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ False ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH2 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH3 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH9 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH14 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH16 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH17 : (i >= 3)) (PreH18 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH19 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : ((0 : Int) <= ((n + 1) * W))) (PreH29 : (((n + 1) * W) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1))) (PreH34 : (P082ColumnProgress n k j i dl pl)) (PreH35 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH2 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH3 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH9 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH14 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH16 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH17 : (i >= 3)) (PreH18 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH19 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : ((0 : Int) <= ((n + 1) * W))) (PreH29 : (((n + 1) * W) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1))) (PreH34 : (P082ColumnProgress n k j i dl pl)) (PreH35 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))) ”
)

noncomputable def solver_safety_wit_42_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH2 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH3 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH9 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH14 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH16 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH17 : (i >= 3)) (PreH18 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH19 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : ((0 : Int) <= ((n + 1) * W))) (PreH29 : (((n + 1) * W) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1))) (PreH34 : (P082ColumnProgress n k j i dl pl)) (PreH35 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_42_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH2 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH3 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH9 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH14 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH16 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH17 : (i >= 3)) (PreH18 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH19 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : ((0 : Int) <= ((n + 1) * W))) (PreH29 : (((n + 1) * W) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1))) (PreH34 : (P082ColumnProgress n k j i dl pl)) (PreH35 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH2 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH3 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH9 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH14 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH16 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH17 : (i >= 3)) (PreH18 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH19 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : ((0 : Int) <= ((n + 1) * W))) (PreH29 : (((n + 1) * W) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1))) (PreH34 : (P082ColumnProgress n k j i dl pl)) (PreH35 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 2)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH2 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH3 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH9 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH14 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH16 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH17 : (i >= 3)) (PreH18 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH19 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : ((0 : Int) <= ((n + 1) * W))) (PreH29 : (((n + 1) * W) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1))) (PreH34 : (P082ColumnProgress n k j i dl pl)) (PreH35 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH6 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH7 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH8 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH6 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH7 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH8 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353)) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH6 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH7 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH8 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353)) ”
)

noncomputable def solver_safety_wit_46_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH6 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH7 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH8 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_46_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH6 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH7 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH8 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353)) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH6 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH7 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH8 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH6 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH7 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH8 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH6 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH7 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH8 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH6 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH7 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH8 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353)) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353)) ”
)

noncomputable def solver_safety_wit_52_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_52_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353)) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH7 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (i >= 3)) (PreH11 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH12 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : ((0 : Int) <= ((n + 1) * W))) (PreH22 : (((n + 1) * W) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1))) (PreH27 : (P082ColumnProgress n k j i dl pl)) (PreH28 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH7 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (i >= 3)) (PreH11 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH12 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : ((0 : Int) <= ((n + 1) * W))) (PreH22 : (((n + 1) * W) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1))) (PreH27 : (P082ColumnProgress n k j i dl pl)) (PreH28 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353)) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH7 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (i >= 3)) (PreH11 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH12 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : ((0 : Int) <= ((n + 1) * W))) (PreH22 : (((n + 1) * W) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1))) (PreH27 : (P082ColumnProgress n k j i dl pl)) (PreH28 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353)) ”
)

noncomputable def solver_safety_wit_58_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH7 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (i >= 3)) (PreH11 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH12 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : ((0 : Int) <= ((n + 1) * W))) (PreH22 : (((n + 1) * W) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1))) (PreH27 : (P082ColumnProgress n k j i dl pl)) (PreH28 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_58_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH7 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (i >= 3)) (PreH11 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH12 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : ((0 : Int) <= ((n + 1) * W))) (PreH22 : (((n + 1) * W) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1))) (PreH27 : (P082ColumnProgress n k j i dl pl)) (PreH28 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353)) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH7 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (i >= 3)) (PreH11 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH12 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : ((0 : Int) <= ((n + 1) * W))) (PreH22 : (((n + 1) * W) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1))) (PreH27 : (P082ColumnProgress n k j i dl pl)) (PreH28 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH7 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (i >= 3)) (PreH11 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH12 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : ((0 : Int) <= ((n + 1) * W))) (PreH22 : (((n + 1) * W) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1))) (PreH27 : (P082ColumnProgress n k j i dl pl)) (PreH28 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH7 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (i >= 3)) (PreH11 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH12 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : ((0 : Int) <= ((n + 1) * W))) (PreH22 : (((n + 1) * W) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1))) (PreH27 : (P082ColumnProgress n k j i dl pl)) (PreH28 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH7 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (i >= 3)) (PreH11 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH12 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : ((0 : Int) <= ((n + 1) * W))) (PreH22 : (((n + 1) * W) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1))) (PreH27 : (P082ColumnProgress n k j i dl pl)) (PreH28 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353)) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353)) ”
)

noncomputable def solver_safety_wit_64_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_64_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353)) ”

noncomputable def solver_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_67 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_68 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_69 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_70 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int)))) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_70_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_70_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int)))) ”

noncomputable def solver_safety_wit_71 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_72 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_73 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_74 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_75 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int)))) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_75_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_75_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int)))) ”

noncomputable def solver_safety_wit_76 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_77 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_78 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_79 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_80 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int)))) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_80_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_80_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int)))) ”

noncomputable def solver_safety_wit_81 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_82 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_83 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_84 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_85 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int)))) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_85_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_85_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int)))) ”

noncomputable def solver_safety_wit_86 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_87 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_88 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_89 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_90 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_91 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_92 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_93 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_94 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_95 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_96 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_97 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : (P082ColumnProgress n k j i dl pl)) (PreH14 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_98 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : (P082ColumnProgress n k j i dl pl)) (PreH14 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_99 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((n * W) + k))) (PreH2 : (((n * W) + k) < ((n + 1) * W))) (PreH3 : (j > k)) (PreH4 : (W = (k + 1))) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= k)) (PreH8 : (k <= (Zmin (n) (10)))) (PreH9 : ((0 : Int) <= ((n + 1) * W))) (PreH10 : (((n + 1) * W) <= UINT_MAX)) (PreH11 : (2 <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (P082ColumnsState n k j dl pl)) (PreH14 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_100 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (n < 2)) (PreH2 : ((0 : Int) <= ((n * W) + k))) (PreH3 : (((n * W) + k) < ((n + 1) * W))) (PreH4 : (j > k)) (PreH5 : (W = (k + 1))) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= k)) (PreH9 : (k <= (Zmin (n) (10)))) (PreH10 : ((0 : Int) <= ((n + 1) * W))) (PreH11 : (((n + 1) * W) <= UINT_MAX)) (PreH12 : (2 <= j)) (PreH13 : (j <= (k + 1))) (PreH14 : (P082ColumnsState n k j dl pl)) (PreH15 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ False ”

noncomputable def solver_safety_wit_101 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (((((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int))) + (Znth (((n - 2) * W) + k) dl (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_102 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int))) + (Znth (((n - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int))) + (Znth (((n - 2) * W) + k) dl (0 : Int)))) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int))) + (Znth (((n - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int))) + (Znth (((n - 2) * W) + k) dl (0 : Int)))) ”
)

noncomputable def solver_safety_wit_102_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int))) + (Znth (((n - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_102_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((-9223372036854775808) <= (((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int))) + (Znth (((n - 2) * W) + k) dl (0 : Int)))) ”

noncomputable def solver_safety_wit_103 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((n - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 2)) ”

noncomputable def solver_safety_wit_104 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int)))) ”
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int)))) ”
)

noncomputable def solver_safety_wit_104_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_104_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((-9223372036854775808) <= ((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int)))) ”

noncomputable def solver_safety_wit_105 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((k - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k - 1)) ”

noncomputable def solver_safety_wit_106 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((n - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 2)) ”

noncomputable def solver_safety_wit_107 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_108 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_109 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_110 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) ,
  (int64Array.full retval_2 (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))
  ** (int64Array.full retval (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))
|--
  EX dl : (List Int), EX pl : (List Int),
  “ ((k + 1) = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * (k + 1))) ” &&
  “ (((n + 1) * (k + 1)) <= UINT_MAX) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (P082InitState n k 1 dl pl) ” &&
  “ (P082SemanticInit n k 1 dl pl) ”
  &&  (int64Array.full retval ((n + 1) * (k + 1)) dl)
  ** (int64Array.full retval_2 ((n + 1) * (k + 1)) pl)
) ∨
(
forall (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) ,
  (int64Array.full retval_2 (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))
  ** (int64Array.full retval (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))
|--
  EX dl : (List Int), EX pl : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * (k + 1))) ” &&
  “ (((n + 1) * (k + 1)) <= UINT_MAX) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (P082InitState n k 1 dl pl) ” &&
  “ (P082SemanticInit n k 1 dl pl) ”
  &&  (int64Array.full retval ((n + 1) * (k + 1)) dl)
  ** (int64Array.full retval_2 ((n + 1) * (k + 1)) pl)
)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : (P082InitState n k i dl pl)) (PreH12 : (P082SemanticInit n k i dl pl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= ((i * W) + 1)) ” &&
  “ (((i * W) + 1) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + 1)) ” &&
  “ ((((i - 1) * W) + 1) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082InitState n k i dl pl) ” &&
  “ (P082SemanticInit n k i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (W <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (W >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i <= n)) (PreH10 : (W = (k + 1))) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= (Zmin (n) (10)))) (PreH15 : ((0 : Int) <= ((n + 1) * W))) (PreH16 : (((n + 1) * W) <= UINT_MAX)) (PreH17 : (1 <= i)) (PreH18 : (i <= (n + 1))) (PreH19 : (P082InitState n k i dl pl)) (PreH20 : (P082SemanticInit n k i dl pl)) ,
  TT && emp 
|--
  “ ((((i - 1) * (k + 1)) + 1) < ((n + 1) * (k + 1))) ” &&
  “ (((i * (k + 1)) + 1) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (W <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (W >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i <= n)) (PreH10 : (W = (k + 1))) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= (Zmin (n) (10)))) (PreH15 : ((0 : Int) <= ((n + 1) * W))) (PreH16 : (((n + 1) * W) <= UINT_MAX)) (PreH17 : (1 <= i)) (PreH18 : (i <= (n + 1))) (PreH19 : (P082InitState n k i dl pl)) (PreH20 : (P082SemanticInit n k i dl pl)) ,
  ((((i - 1) * (k + 1)) + 1) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (W <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (W >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i <= n)) (PreH10 : (W = (k + 1))) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= (Zmin (n) (10)))) (PreH15 : ((0 : Int) <= ((n + 1) * W))) (PreH16 : (((n + 1) * W) <= UINT_MAX)) (PreH17 : (1 <= i)) (PreH18 : (i <= (n + 1))) (PreH19 : (P082InitState n k i dl pl)) (PreH20 : (P082SemanticInit n k i dl pl)) ,
  (((i * (k + 1)) + 1) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) ((Z.rem ((Znth (((i - 1) * W) + 1) pl (0 : Int)) + 1) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
|--
  EX dl_2 : (List Int), EX pl_2 : (List Int),
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (P082InitState n k (i + 1) dl_2 pl_2) ” &&
  “ (P082SemanticInit n k (i + 1) dl_2 pl_2) ”
  &&  (int64Array.full dp ((n + 1) * W) dl_2)
  ** (int64Array.full pref ((n + 1) * W) pl_2)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  TT && emp 
|--
  “ (P082SemanticInit n k (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + 1)) (1) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + 1)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + 1) pl (0 : Int)) + 1) 998244353)) (pl))) ” &&
  “ (P082InitState n k (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + 1)) (1) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + 1)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + 1) pl (0 : Int)) + 1) 998244353)) (pl))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (P082SemanticInit n k (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + 1)) (1) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + 1)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + 1) pl (0 : Int)) + 1) 998244353)) (pl)))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (P082InitState n k (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + 1)) (1) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + 1)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + 1) pl (0 : Int)) + 1) 998244353)) (pl)))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : (P082InitState n k i dl pl)) (PreH12 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  EX dl_2 : (List Int), EX pl_2 : (List Int),
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (k + 1)) ” &&
  “ (P082ColumnsState n k 2 dl_2 pl_2) ” &&
  “ (P082SemanticColumns n k 2 dl_2 pl_2) ”
  &&  (int64Array.full dp ((n + 1) * W) dl_2)
  ** (int64Array.full pref ((n + 1) * W) pl_2)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : (P082InitState n k i dl pl)) (PreH12 : (P082SemanticInit n k i dl pl)) ,
  TT && emp 
|--
  “ (P082SemanticColumns n k 2 dl pl) ” &&
  “ (P082ColumnsState n k 2 dl pl) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : (P082InitState n k i dl pl)) (PreH12 : (P082SemanticInit n k i dl pl)) ,
  (P082SemanticColumns n k 2 dl pl)

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : (P082InitState n k i dl pl)) (PreH12 : (P082SemanticInit n k i dl pl)) ,
  (P082ColumnsState n k 2 dl pl)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= (k + 1))) (PreH11 : (P082ColumnsState n k j dl pl)) (PreH12 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  EX dl_2 : (List Int), EX pl_2 : (List Int),
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j 1 dl_2 pl_2) ” &&
  “ (P082SemanticProgress n k j 1 dl_2 pl_2) ”
  &&  (int64Array.full dp ((n + 1) * W) dl_2)
  ** (int64Array.full pref ((n + 1) * W) pl_2)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= (k + 1))) (PreH11 : (P082ColumnsState n k j dl pl)) (PreH12 : (P082SemanticColumns n k j dl pl)) ,
  TT && emp 
|--
  “ (P082SemanticProgress n k j 1 dl pl) ” &&
  “ (P082ColumnProgress n k j 1 dl pl) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= (k + 1))) (PreH11 : (P082ColumnsState n k j dl pl)) (PreH12 : (P082SemanticColumns n k j dl pl)) ,
  (P082SemanticProgress n k j 1 dl pl)

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= (k + 1))) (PreH11 : (P082ColumnsState n k j dl pl)) (PreH12 : (P082SemanticColumns n k j dl pl)) ,
  (P082ColumnProgress n k j 1 dl pl)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : (P082ColumnProgress n k j i dl pl)) (PreH14 : (P082SemanticProgress n k j i dl pl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (j >= INT_MIN)) (PreH8 : (W >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ ((((i - 1) * (k + 1)) + (j - 1)) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (j >= INT_MIN)) (PreH8 : (W >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  ((((i - 1) * (k + 1)) + (j - 1)) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (i >= 3)) (PreH2 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH3 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH4 : (k <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (i <= n)) (PreH7 : (W = (k + 1))) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= (Zmin (n) (10)))) (PreH12 : ((0 : Int) <= ((n + 1) * W))) (PreH13 : (((n + 1) * W) <= UINT_MAX)) (PreH14 : (2 <= j)) (PreH15 : (j <= k)) (PreH16 : (1 <= i)) (PreH17 : (i <= (n + 1))) (PreH18 : (P082ColumnProgress n k j i dl pl)) (PreH19 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH13 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH14 : (k <= INT_MAX)) (PreH15 : (k >= INT_MIN)) (PreH16 : (i <= n)) (PreH17 : (W = (k + 1))) (PreH18 : (2 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (2 <= k)) (PreH21 : (k <= (Zmin (n) (10)))) (PreH22 : ((0 : Int) <= ((n + 1) * W))) (PreH23 : (((n + 1) * W) <= UINT_MAX)) (PreH24 : (2 <= j)) (PreH25 : (j <= k)) (PreH26 : (1 <= i)) (PreH27 : (i <= (n + 1))) (PreH28 : (P082ColumnProgress n k j i dl pl)) (PreH29 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ ((((i - 2) * (k + 1)) + (j - 1)) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH13 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH14 : (k <= INT_MAX)) (PreH15 : (k >= INT_MIN)) (PreH16 : (i <= n)) (PreH17 : (W = (k + 1))) (PreH18 : (2 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (2 <= k)) (PreH21 : (k <= (Zmin (n) (10)))) (PreH22 : ((0 : Int) <= ((n + 1) * W))) (PreH23 : (((n + 1) * W) <= UINT_MAX)) (PreH24 : (2 <= j)) (PreH25 : (j <= k)) (PreH26 : (1 <= i)) (PreH27 : (i <= (n + 1))) (PreH28 : (P082ColumnProgress n k j i dl pl)) (PreH29 : (P082SemanticProgress n k j i dl pl)) ,
  ((((i - 2) * (k + 1)) + (j - 1)) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (j = k)) (PreH2 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH3 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH6 : (i >= 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH2 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j = k)) (PreH12 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH13 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH14 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH15 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH16 : (i >= 3)) (PreH17 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH18 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : (k <= INT_MAX)) (PreH20 : (k >= INT_MIN)) (PreH21 : (i <= n)) (PreH22 : (W = (k + 1))) (PreH23 : (2 <= n)) (PreH24 : (n <= 200000)) (PreH25 : (2 <= k)) (PreH26 : (k <= (Zmin (n) (10)))) (PreH27 : ((0 : Int) <= ((n + 1) * W))) (PreH28 : (((n + 1) * W) <= UINT_MAX)) (PreH29 : (2 <= j)) (PreH30 : (j <= k)) (PreH31 : (1 <= i)) (PreH32 : (i <= (n + 1))) (PreH33 : (P082ColumnProgress n k j i dl pl)) (PreH34 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ ((((i - 1) * (k + 1)) + k) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH2 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j = k)) (PreH12 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH13 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH14 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH15 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH16 : (i >= 3)) (PreH17 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH18 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : (k <= INT_MAX)) (PreH20 : (k >= INT_MIN)) (PreH21 : (i <= n)) (PreH22 : (W = (k + 1))) (PreH23 : (2 <= n)) (PreH24 : (n <= 200000)) (PreH25 : (2 <= k)) (PreH26 : (k <= (Zmin (n) (10)))) (PreH27 : ((0 : Int) <= ((n + 1) * W))) (PreH28 : (((n + 1) * W) <= UINT_MAX)) (PreH29 : (2 <= j)) (PreH30 : (j <= k)) (PreH31 : (1 <= i)) (PreH32 : (i <= (n + 1))) (PreH33 : (P082ColumnProgress n k j i dl pl)) (PreH34 : (P082SemanticProgress n k j i dl pl)) ,
  ((((i - 1) * (k + 1)) + k) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (j = k)) (PreH2 : (i < 3)) (PreH3 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH4 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (2 <= j)) (PreH16 : (j <= k)) (PreH17 : (1 <= i)) (PreH18 : (i <= (n + 1))) (PreH19 : (P082ColumnProgress n k j i dl pl)) (PreH20 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j = k)) (PreH12 : (i < 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ ((((i - 1) * (k + 1)) + k) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j = k)) (PreH12 : (i < 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  ((((i - 1) * (k + 1)) + k) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (i >= 3)) (PreH2 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH3 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH6 : (j <= INT_MAX)) (PreH7 : (j >= INT_MIN)) (PreH8 : (j = k)) (PreH9 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH10 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH12 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH13 : (i >= 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((0 : Int) <= (((i - 2) * W) + k)) ” &&
  “ ((((i - 2) * W) + k) < ((n + 1) * W)) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH2 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ ((((i - 2) * (k + 1)) + k) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH2 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  ((((i - 2) * (k + 1)) + k) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH2 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH3 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH9 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH14 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH16 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH17 : (i >= 3)) (PreH18 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH19 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : ((0 : Int) <= ((n + 1) * W))) (PreH29 : (((n + 1) * W) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1))) (PreH34 : (P082ColumnProgress n k j i dl pl)) (PreH35 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + k)) ” &&
  “ ((((i - 2) * W) + k) < ((n + 1) * W)) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH2 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH10 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH11 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH12 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH13 : (i >= 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH15 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH16 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH17 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH18 : (j <= INT_MAX)) (PreH19 : (j >= INT_MIN)) (PreH20 : (j = k)) (PreH21 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH22 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH23 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH24 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH25 : (i >= 3)) (PreH26 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH27 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH28 : (k <= INT_MAX)) (PreH29 : (k >= INT_MIN)) (PreH30 : (i <= n)) (PreH31 : (W = (k + 1))) (PreH32 : (2 <= n)) (PreH33 : (n <= 200000)) (PreH34 : (2 <= k)) (PreH35 : (k <= (Zmin (n) (10)))) (PreH36 : ((0 : Int) <= ((n + 1) * W))) (PreH37 : (((n + 1) * W) <= UINT_MAX)) (PreH38 : (2 <= j)) (PreH39 : (j <= k)) (PreH40 : (1 <= i)) (PreH41 : (i <= (n + 1))) (PreH42 : (P082ColumnProgress n k j i dl pl)) (PreH43 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ (((i * (k + 1)) + k) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH2 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH10 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH11 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH12 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH13 : (i >= 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH15 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH16 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH17 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH18 : (j <= INT_MAX)) (PreH19 : (j >= INT_MIN)) (PreH20 : (j = k)) (PreH21 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH22 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH23 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH24 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH25 : (i >= 3)) (PreH26 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH27 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH28 : (k <= INT_MAX)) (PreH29 : (k >= INT_MIN)) (PreH30 : (i <= n)) (PreH31 : (W = (k + 1))) (PreH32 : (2 <= n)) (PreH33 : (n <= 200000)) (PreH34 : (2 <= k)) (PreH35 : (k <= (Zmin (n) (10)))) (PreH36 : ((0 : Int) <= ((n + 1) * W))) (PreH37 : (((n + 1) * W) <= UINT_MAX)) (PreH38 : (2 <= j)) (PreH39 : (j <= k)) (PreH40 : (1 <= i)) (PreH41 : (i <= (n + 1))) (PreH42 : (P082ColumnProgress n k j i dl pl)) (PreH43 : (P082SemanticProgress n k j i dl pl)) ,
  (((i * (k + 1)) + k) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (i < 3)) (PreH2 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH3 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH6 : (j <= INT_MAX)) (PreH7 : (j >= INT_MIN)) (PreH8 : (j = k)) (PreH9 : (i < 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH11 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH12 : (k <= INT_MAX)) (PreH13 : (k >= INT_MIN)) (PreH14 : (i <= n)) (PreH15 : (W = (k + 1))) (PreH16 : (2 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= (Zmin (n) (10)))) (PreH20 : ((0 : Int) <= ((n + 1) * W))) (PreH21 : (((n + 1) * W) <= UINT_MAX)) (PreH22 : (2 <= j)) (PreH23 : (j <= k)) (PreH24 : (1 <= i)) (PreH25 : (i <= (n + 1))) (PreH26 : (P082ColumnProgress n k j i dl pl)) (PreH27 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH2 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (i < 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH13 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (i < 3)) (PreH18 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH19 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : ((0 : Int) <= ((n + 1) * W))) (PreH29 : (((n + 1) * W) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1))) (PreH34 : (P082ColumnProgress n k j i dl pl)) (PreH35 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ (((i * (k + 1)) + k) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH2 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (i < 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH13 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (i < 3)) (PreH18 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH19 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : ((0 : Int) <= ((n + 1) * W))) (PreH29 : (((n + 1) * W) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1))) (PreH34 : (P082ColumnProgress n k j i dl pl)) (PreH35 : (P082SemanticProgress n k j i dl pl)) ,
  (((i * (k + 1)) + k) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_10_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (j ≠ k)) (PreH2 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH3 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH6 : (i >= 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j ≠ k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH2 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j ≠ k)) (PreH12 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH13 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH14 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH15 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH16 : (i >= 3)) (PreH17 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH18 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : (k <= INT_MAX)) (PreH20 : (k >= INT_MIN)) (PreH21 : (i <= n)) (PreH22 : (W = (k + 1))) (PreH23 : (2 <= n)) (PreH24 : (n <= 200000)) (PreH25 : (2 <= k)) (PreH26 : (k <= (Zmin (n) (10)))) (PreH27 : ((0 : Int) <= ((n + 1) * W))) (PreH28 : (((n + 1) * W) <= UINT_MAX)) (PreH29 : (2 <= j)) (PreH30 : (j <= k)) (PreH31 : (1 <= i)) (PreH32 : (i <= (n + 1))) (PreH33 : (P082ColumnProgress n k j i dl pl)) (PreH34 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ (((i * (k + 1)) + j) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH2 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j ≠ k)) (PreH12 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH13 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH14 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH15 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH16 : (i >= 3)) (PreH17 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH18 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : (k <= INT_MAX)) (PreH20 : (k >= INT_MIN)) (PreH21 : (i <= n)) (PreH22 : (W = (k + 1))) (PreH23 : (2 <= n)) (PreH24 : (n <= 200000)) (PreH25 : (2 <= k)) (PreH26 : (k <= (Zmin (n) (10)))) (PreH27 : ((0 : Int) <= ((n + 1) * W))) (PreH28 : (((n + 1) * W) <= UINT_MAX)) (PreH29 : (2 <= j)) (PreH30 : (j <= k)) (PreH31 : (1 <= i)) (PreH32 : (i <= (n + 1))) (PreH33 : (P082ColumnProgress n k j i dl pl)) (PreH34 : (P082SemanticProgress n k j i dl pl)) ,
  (((i * (k + 1)) + j) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_10_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (j ≠ k)) (PreH2 : (i < 3)) (PreH3 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH4 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (2 <= j)) (PreH16 : (j <= k)) (PreH17 : (1 <= i)) (PreH18 : (i <= (n + 1))) (PreH19 : (P082ColumnProgress n k j i dl pl)) (PreH20 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j ≠ k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j ≠ k)) (PreH12 : (i < 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ (((i * (k + 1)) + j) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j ≠ k)) (PreH12 : (i < 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (((i * (k + 1)) + j) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_11_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH6 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH7 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH8 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + k)) ” &&
  “ ((((i - 2) * W) + k) < ((n + 1) * W)) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))

noncomputable def solver_entail_wit_11_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int)))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))

noncomputable def solver_entail_wit_11_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH7 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (i >= 3)) (PreH11 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH12 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : ((0 : Int) <= ((n + 1) * W))) (PreH22 : (((n + 1) * W) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1))) (PreH27 : (P082ColumnProgress n k j i dl pl)) (PreH28 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j ≠ k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int)))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((0 : Int) <= ((i * W) + j))) (PreH10 : (((i * W) + j) < ((n + 1) * W))) (PreH11 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH13 : (j ≠ k)) (PreH14 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH15 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH17 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH18 : (i >= 3)) (PreH19 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH20 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : (k <= INT_MAX)) (PreH22 : (k >= INT_MIN)) (PreH23 : (i <= n)) (PreH24 : (W = (k + 1))) (PreH25 : (2 <= n)) (PreH26 : (n <= 200000)) (PreH27 : (2 <= k)) (PreH28 : (k <= (Zmin (n) (10)))) (PreH29 : ((0 : Int) <= ((n + 1) * W))) (PreH30 : (((n + 1) * W) <= UINT_MAX)) (PreH31 : (2 <= j)) (PreH32 : (j <= k)) (PreH33 : (1 <= i)) (PreH34 : (i <= (n + 1))) (PreH35 : (P082ColumnProgress n k j i dl pl)) (PreH36 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ ((((i - 1) * (k + 1)) + j) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((0 : Int) <= ((i * W) + j))) (PreH10 : (((i * W) + j) < ((n + 1) * W))) (PreH11 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH13 : (j ≠ k)) (PreH14 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH15 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH17 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH18 : (i >= 3)) (PreH19 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH20 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : (k <= INT_MAX)) (PreH22 : (k >= INT_MIN)) (PreH23 : (i <= n)) (PreH24 : (W = (k + 1))) (PreH25 : (2 <= n)) (PreH26 : (n <= 200000)) (PreH27 : (2 <= k)) (PreH28 : (k <= (Zmin (n) (10)))) (PreH29 : ((0 : Int) <= ((n + 1) * W))) (PreH30 : (((n + 1) * W) <= UINT_MAX)) (PreH31 : (2 <= j)) (PreH32 : (j <= k)) (PreH33 : (1 <= i)) (PreH34 : (i <= (n + 1))) (PreH35 : (P082ColumnProgress n k j i dl pl)) (PreH36 : (P082SemanticProgress n k j i dl pl)) ,
  ((((i - 1) * (k + 1)) + j) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_11_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j ≠ k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
  ** ((( &( "val" ) )) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((0 : Int) <= ((i * W) + j))) (PreH10 : (((i * W) + j) < ((n + 1) * W))) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH12 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH13 : (j ≠ k)) (PreH14 : (i < 3)) (PreH15 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH16 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH17 : (k <= INT_MAX)) (PreH18 : (k >= INT_MIN)) (PreH19 : (i <= n)) (PreH20 : (W = (k + 1))) (PreH21 : (2 <= n)) (PreH22 : (n <= 200000)) (PreH23 : (2 <= k)) (PreH24 : (k <= (Zmin (n) (10)))) (PreH25 : ((0 : Int) <= ((n + 1) * W))) (PreH26 : (((n + 1) * W) <= UINT_MAX)) (PreH27 : (2 <= j)) (PreH28 : (j <= k)) (PreH29 : (1 <= i)) (PreH30 : (i <= (n + 1))) (PreH31 : (P082ColumnProgress n k j i dl pl)) (PreH32 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ ((((i - 1) * (k + 1)) + j) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((0 : Int) <= ((i * W) + j))) (PreH10 : (((i * W) + j) < ((n + 1) * W))) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH12 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH13 : (j ≠ k)) (PreH14 : (i < 3)) (PreH15 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH16 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH17 : (k <= INT_MAX)) (PreH18 : (k >= INT_MIN)) (PreH19 : (i <= n)) (PreH20 : (W = (k + 1))) (PreH21 : (2 <= n)) (PreH22 : (n <= 200000)) (PreH23 : (2 <= k)) (PreH24 : (k <= (Zmin (n) (10)))) (PreH25 : ((0 : Int) <= ((n + 1) * W))) (PreH26 : (((n + 1) * W) <= UINT_MAX)) (PreH27 : (2 <= j)) (PreH28 : (j <= k)) (PreH29 : (1 <= i)) (PreH30 : (i <= (n + 1))) (PreH31 : (P082ColumnProgress n k j i dl pl)) (PreH32 : (P082SemanticProgress n k j i dl pl)) ,
  ((((i - 1) * (k + 1)) + j) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
|--
  EX dl_2 : (List Int), EX pl_2 : (List Int),
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j (i + 1) dl_2 pl_2) ” &&
  “ (P082SemanticProgress n k j (i + 1) dl_2 pl_2) ”
  &&  (int64Array.full dp ((n + 1) * W) dl_2)
  ** (int64Array.full pref ((n + 1) * W) pl_2)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ (P082SemanticProgress n k k (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (k - 1)) dl (0 : Int))) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) - (Znth (((i - 2) * (k + 1)) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + k) pl (0 : Int)) + (Znth ((i * (k + 1)) + k) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (k - 1)) dl (0 : Int))) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) - (Znth (((i - 2) * (k + 1)) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl))) ” &&
  “ (P082ColumnProgress n k k (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (k - 1)) dl (0 : Int))) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) - (Znth (((i - 2) * (k + 1)) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + k) pl (0 : Int)) + (Znth ((i * (k + 1)) + k) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (k - 1)) dl (0 : Int))) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) - (Znth (((i - 2) * (k + 1)) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl))) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (P082SemanticProgress n k k (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (k - 1)) dl (0 : Int))) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) - (Znth (((i - 2) * (k + 1)) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + k) pl (0 : Int)) + (Znth ((i * (k + 1)) + k) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (k - 1)) dl (0 : Int))) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) - (Znth (((i - 2) * (k + 1)) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))

noncomputable def solver_entail_wit_12_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (P082ColumnProgress n k k (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (k - 1)) dl (0 : Int))) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) - (Znth (((i - 2) * (k + 1)) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + k) pl (0 : Int)) + (Znth ((i * (k + 1)) + k) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (k - 1)) dl (0 : Int))) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) - (Znth (((i - 2) * (k + 1)) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))

noncomputable def solver_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
|--
  EX dl_2 : (List Int), EX pl_2 : (List Int),
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j (i + 1) dl_2 pl_2) ” &&
  “ (P082SemanticProgress n k j (i + 1) dl_2 pl_2) ”
  &&  (int64Array.full dp ((n + 1) * W) dl_2)
  ** (int64Array.full pref ((n + 1) * W) pl_2)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ (P082SemanticProgress n k k (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + k) pl (0 : Int)) + (Znth ((i * (k + 1)) + k) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl))) ” &&
  “ (P082ColumnProgress n k k (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + k) pl (0 : Int)) + (Znth ((i * (k + 1)) + k) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl))) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (P082SemanticProgress n k k (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + k) pl (0 : Int)) + (Znth ((i * (k + 1)) + k) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))

noncomputable def solver_entail_wit_12_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (P082ColumnProgress n k k (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + k) pl (0 : Int)) + (Znth ((i * (k + 1)) + k) ((@replace_Znth Int) (((i * (k + 1)) + k)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (k - 1)) pl (0 : Int)) + (Znth (((i - 1) * (k + 1)) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))

noncomputable def solver_entail_wit_12_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
|--
  EX dl_2 : (List Int), EX pl_2 : (List Int),
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j (i + 1) dl_2 pl_2) ” &&
  “ (P082SemanticProgress n k j (i + 1) dl_2 pl_2) ”
  &&  (int64Array.full dp ((n + 1) * W) dl_2)
  ** (int64Array.full pref ((n + 1) * W) pl_2)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ (P082SemanticProgress n k j (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + j) pl (0 : Int)) + (Znth ((i * (k + 1)) + j) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl))) ” &&
  “ (P082ColumnProgress n k j (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + j) pl (0 : Int)) + (Znth ((i * (k + 1)) + j) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl))) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (P082SemanticProgress n k j (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + j) pl (0 : Int)) + (Znth ((i * (k + 1)) + j) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))

noncomputable def solver_entail_wit_12_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (P082ColumnProgress n k j (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + j) pl (0 : Int)) + (Znth ((i * (k + 1)) + j) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * (k + 1)) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))

noncomputable def solver_entail_wit_12_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Znth (((i - 1) * W) + j) pl (0 : Int)) + (Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
|--
  EX dl_2 : (List Int), EX pl_2 : (List Int),
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j (i + 1) dl_2 pl_2) ” &&
  “ (P082SemanticProgress n k j (i + 1) dl_2 pl_2) ”
  &&  (int64Array.full dp ((n + 1) * W) dl_2)
  ** (int64Array.full pref ((n + 1) * W) pl_2)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ (P082SemanticProgress n k j (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + j) pl (0 : Int)) + (Znth ((i * (k + 1)) + j) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl))) ” &&
  “ (P082ColumnProgress n k j (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + j) pl (0 : Int)) + (Znth ((i * (k + 1)) + j) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl))) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (P082SemanticProgress n k j (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + j) pl (0 : Int)) + (Znth ((i * (k + 1)) + j) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))

noncomputable def solver_entail_wit_12_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (P082ColumnProgress n k j (i + 1) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Znth (((i - 1) * (k + 1)) + j) pl (0 : Int)) + (Znth ((i * (k + 1)) + j) ((@replace_Znth Int) (((i * (k + 1)) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * (k + 1)) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))) 998244353)) (pl)))

noncomputable def solver_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : (P082ColumnProgress n k j i dl pl)) (PreH14 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  EX dl_2 : (List Int), EX pl_2 : (List Int),
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= (j + 1)) ” &&
  “ ((j + 1) <= (k + 1)) ” &&
  “ (P082ColumnsState n k (j + 1) dl_2 pl_2) ” &&
  “ (P082SemanticColumns n k (j + 1) dl_2 pl_2) ”
  &&  (int64Array.full dp ((n + 1) * W) dl_2)
  ** (int64Array.full pref ((n + 1) * W) pl_2)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : (P082ColumnProgress n k j i dl pl)) (PreH14 : (P082SemanticProgress n k j i dl pl)) ,
  TT && emp 
|--
  “ (P082SemanticColumns n k (j + 1) dl pl) ” &&
  “ (P082ColumnsState n k (j + 1) dl pl) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : (P082ColumnProgress n k j i dl pl)) (PreH14 : (P082SemanticProgress n k j i dl pl)) ,
  (P082SemanticColumns n k (j + 1) dl pl)

noncomputable def solver_entail_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : (P082ColumnProgress n k j i dl pl)) (PreH14 : (P082SemanticProgress n k j i dl pl)) ,
  (P082ColumnsState n k (j + 1) dl pl)

noncomputable def solver_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (j > k)) (PreH2 : (W = (k + 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : ((0 : Int) <= ((n + 1) * W))) (PreH8 : (((n + 1) * W) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= (k + 1))) (PreH11 : (P082ColumnsState n k j dl pl)) (PreH12 : (P082SemanticColumns n k j dl pl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= ((n * W) + k)) ” &&
  “ (((n * W) + k) < ((n + 1) * W)) ” &&
  “ (j > k) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= (k + 1)) ” &&
  “ (P082ColumnsState n k j dl pl) ” &&
  “ (P082SemanticColumns n k j dl pl) ”
  &&  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) ,
forall (PreH1 : (W <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (W >= INT_MIN)) (PreH5 : (k >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j > k)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (2 <= j)) (PreH16 : (j <= (k + 1))) (PreH17 : (P082ColumnsState n k j dl pl)) (PreH18 : (P082SemanticColumns n k j dl pl)) ,
  TT && emp 
|--
  “ (((n * (k + 1)) + k) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) ,
forall (PreH1 : (W <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (W >= INT_MIN)) (PreH5 : (k >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j > k)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (2 <= j)) (PreH16 : (j <= (k + 1))) (PreH17 : (P082ColumnsState n k j dl pl)) (PreH18 : (P082SemanticColumns n k j dl pl)) ,
  (((n * (k + 1)) + k) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (n >= 2)) (PreH2 : ((0 : Int) <= ((n * W) + k))) (PreH3 : (((n * W) + k) < ((n + 1) * W))) (PreH4 : (j > k)) (PreH5 : (W = (k + 1))) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= k)) (PreH9 : (k <= (Zmin (n) (10)))) (PreH10 : ((0 : Int) <= ((n + 1) * W))) (PreH11 : (((n + 1) * W) <= UINT_MAX)) (PreH12 : (2 <= j)) (PreH13 : (j <= (k + 1))) (PreH14 : (P082ColumnsState n k j dl pl)) (PreH15 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((n - 2) * W) + (k - 1))) ” &&
  “ ((((n - 2) * W) + (k - 1)) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((n - 2) * W) + k)) ” &&
  “ ((((n - 2) * W) + k) < ((n + 1) * W)) ” &&
  “ ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (n >= 2) ” &&
  “ ((0 : Int) <= ((n * W) + k)) ” &&
  “ (((n * W) + k) < ((n + 1) * W)) ” &&
  “ (j > k) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= (k + 1)) ” &&
  “ (P082ColumnsState n k j dl pl) ” &&
  “ (P082SemanticColumns n k j dl pl) ”
  &&  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (int64Array.full dp ((n + 1) * W) dl)
  ** ((( &( "ans" ) )) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (int64Array.full pref ((n + 1) * W) pl)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) ,
forall (PreH1 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH3 : (k <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (n >= 2)) (PreH10 : ((0 : Int) <= ((n * W) + k))) (PreH11 : (((n * W) + k) < ((n + 1) * W))) (PreH12 : (j > k)) (PreH13 : (W = (k + 1))) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= k)) (PreH17 : (k <= (Zmin (n) (10)))) (PreH18 : ((0 : Int) <= ((n + 1) * W))) (PreH19 : (((n + 1) * W) <= UINT_MAX)) (PreH20 : (2 <= j)) (PreH21 : (j <= (k + 1))) (PreH22 : (P082ColumnsState n k j dl pl)) (PreH23 : (P082SemanticColumns n k j dl pl)) ,
  TT && emp 
|--
  “ ((((n - 2) * (k + 1)) + k) < ((n + 1) * (k + 1))) ” &&
  “ ((((n - 2) * (k + 1)) + (k - 1)) < ((n + 1) * (k + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) ,
forall (PreH1 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH3 : (k <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (n >= 2)) (PreH10 : ((0 : Int) <= ((n * W) + k))) (PreH11 : (((n * W) + k) < ((n + 1) * W))) (PreH12 : (j > k)) (PreH13 : (W = (k + 1))) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= k)) (PreH17 : (k <= (Zmin (n) (10)))) (PreH18 : ((0 : Int) <= ((n + 1) * W))) (PreH19 : (((n + 1) * W) <= UINT_MAX)) (PreH20 : (2 <= j)) (PreH21 : (j <= (k + 1))) (PreH22 : (P082ColumnsState n k j dl pl)) (PreH23 : (P082SemanticColumns n k j dl pl)) ,
  ((((n - 2) * (k + 1)) + k) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) ,
forall (PreH1 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH3 : (k <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (n >= 2)) (PreH10 : ((0 : Int) <= ((n * W) + k))) (PreH11 : (((n * W) + k) < ((n + 1) * W))) (PreH12 : (j > k)) (PreH13 : (W = (k + 1))) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= k)) (PreH17 : (k <= (Zmin (n) (10)))) (PreH18 : ((0 : Int) <= ((n + 1) * W))) (PreH19 : (((n + 1) * W) <= UINT_MAX)) (PreH20 : (2 <= j)) (PreH21 : (j <= (k + 1))) (PreH22 : (P082ColumnsState n k j dl pl)) (PreH23 : (P082SemanticColumns n k j dl pl)) ,
  ((((n - 2) * (k + 1)) + (k - 1)) < ((n + 1) * (k + 1)))

noncomputable def solver_entail_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  EX dl_2 : (List Int), EX pl_2 : (List Int),
  “ (W = (k + 1)) ” &&
  “ (P082FinalValue n k dl_2 (Z.rem (((Znth ((n * W) + k) dl (0 : Int)) + (Znth (((n - 2) * W) + (k - 1)) dl (0 : Int))) + (Znth (((n - 2) * W) + k) dl (0 : Int))) 998244353)) ”
  &&  (int64Array.full dp ((n + 1) * W) dl_2)
  ** (int64Array.full pref ((n + 1) * W) pl_2)
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  TT && emp 
|--
  “ (P082FinalValue n k dl (Z.rem (((Znth ((n * (k + 1)) + k) dl (0 : Int)) + (Znth (((n - 2) * (k + 1)) + (k - 1)) dl (0 : Int))) + (Znth (((n - 2) * (k + 1)) + k) dl (0 : Int))) 998244353)) ”
  &&  emp
)

noncomputable def solver_entail_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (P082FinalValue n k dl (Z.rem (((Znth ((n * (k + 1)) + k) dl (0 : Int)) + (Znth (((n - 2) * (k + 1)) + (k - 1)) dl (0 : Int))) + (Znth (((n - 2) * (k + 1)) + k) dl (0 : Int))) 998244353))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (dl : (List Int)) (W : Int) (ans : Int) ,
forall (PreH1 : (W = (k + 1))) (PreH2 : (P082FinalValue n k dl ans)) ,
  TT && emp 
|--
  “ (Spec n k ans) ”
  &&  emp
) ∨
(
forall (n : Int) (k : Int) (dl : (List Int)) (W : Int) (ans : Int) ,
forall (PreH1 : (W = (k + 1))) (PreH2 : (P082FinalValue n k dl ans)) ,
  TT && emp 
|--
  “ (Spec n k ans) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (W : Int) (ans : Int) ,
forall (PreH1 : (W = (k + 1))) (PreH2 : (P082FinalValue n k dl ans)) ,
  (Spec n k ans)

noncomputable def solver_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= k)) (PreH5 : (k <= (Zmin (n) (10)))) ,
  ((( &( "pref" ) )) # Ptr |->_)
  ** (int64Array.full retval (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval))
  ** ((( &( "W" ) )) # Int |-> ((k + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= (unsigned_last_nbits (((n + 1) * (k + 1))) (32))) ”
) ∨
(
forall (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((k + 1) <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((k + 1) >= INT_MIN)) (PreH7 : (retval ≠ (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= (Zmin (n) (10)))) ,
  ((( &( "pref" ) )) # Ptr |->_)
  ** (int64Array.full retval (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval))
  ** ((( &( "W" ) )) # Int |-> ((k + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= (unsigned_last_nbits (((n + 1) * (k + 1))) (32))) ”
)

noncomputable def solver_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((k + 1) <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((k + 1) >= INT_MIN)) (PreH7 : (retval ≠ (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= (Zmin (n) (10)))) ,
  ((( &( "pref" ) )) # Ptr |->_)
  ** (int64Array.full retval (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval))
  ** ((( &( "W" ) )) # Int |-> ((k + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= (unsigned_last_nbits (((n + 1) * (k + 1))) (32))) ”

noncomputable def solver_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= k)) (PreH5 : (k <= (Zmin (n) (10)))) ,
  (int64Array.full retval (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))
|--
  “ ((0 : Int) <= (unsigned_last_nbits (((n + 1) * (k + 1))) (32))) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ”
  &&  (int64Array.full retval (unsigned_last_nbits (((n + 1) * (k + 1))) (32)) ((@repeat_Z Int) ((0 : Int)) ((unsigned_last_nbits (((n + 1) * (k + 1))) (32)))))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_1_pure (programVariables := programVariables) -> solver_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (k : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))) ,
  ((( &( "dp" ) )) # Ptr |->_)
  ** ((( &( "W" ) )) # Int |-> ((k + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= (unsigned_last_nbits (((n + 1) * (k + 1))) (32))) ”
) ∨
(
forall (n : Int) (k : Int) ,
forall (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((k + 1) <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((k + 1) >= INT_MIN)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) ,
  ((( &( "dp" ) )) # Ptr |->_)
  ** ((( &( "W" ) )) # Int |-> ((k + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= (unsigned_last_nbits (((n + 1) * (k + 1))) (32))) ”
)

noncomputable def solver_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) ,
forall (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((k + 1) <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((k + 1) >= INT_MIN)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) ,
  ((( &( "dp" ) )) # Ptr |->_)
  ** ((( &( "W" ) )) # Int |-> ((k + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= (unsigned_last_nbits (((n + 1) * (k + 1))) (32))) ”

noncomputable def solver_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))) ,
  TT && emp 
|--
  “ ((0 : Int) <= (unsigned_last_nbits (((n + 1) * (k + 1))) (32))) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ”
  &&  emp

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_2_pure (programVariables := programVariables) -> solver_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= ((i * W) + 1)) ” &&
  “ (((i * W) + 1) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + 1)) ” &&
  “ ((((i - 1) * W) + 1) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082InitState n k i dl pl) ” &&
  “ (P082SemanticInit n k i dl pl) ”
  &&  (((dp + (((i * W) + 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i dp ((i * W) + 1) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= ((i * W) + 1)) ” &&
  “ (((i * W) + 1) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + 1)) ” &&
  “ ((((i - 1) * W) + 1) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082InitState n k i dl pl) ” &&
  “ (P082SemanticInit n k i dl pl) ”
  &&  (((pref + ((((i - 1) * W) + 1) * sizeof(INT64)))) # Int64 |-> ((Znth (((i - 1) * W) + 1) pl (0 : Int))))
  ** (int64Array.missing_i pref (((i - 1) * W) + 1) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + 1))) (PreH2 : (((i * W) + 1) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((i - 1) * W) + 1))) (PreH4 : ((((i - 1) * W) + 1) < ((n + 1) * W))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : ((0 : Int) <= ((n + 1) * W))) (PreH14 : (((n + 1) * W) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082InitState n k i dl pl)) (PreH18 : (P082SemanticInit n k i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))
|--
  “ ((0 : Int) <= ((i * W) + 1)) ” &&
  “ (((i * W) + 1) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + 1)) ” &&
  “ ((((i - 1) * W) + 1) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082InitState n k i dl pl) ” &&
  “ (P082SemanticInit n k i dl pl) ”
  &&  (((pref + (((i * W) + 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pref ((i * W) + 1) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + 1)) (1) (dl)))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH2 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : (k <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (W = (k + 1))) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) (PreH11 : ((0 : Int) <= ((n + 1) * W))) (PreH12 : (((n + 1) * W) <= UINT_MAX)) (PreH13 : (2 <= j)) (PreH14 : (j <= k)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (P082ColumnProgress n k j i dl pl)) (PreH18 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((pref + ((((i - 1) * W) + (j - 1)) * sizeof(INT64)))) # Int64 |-> ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int))))
  ** (int64Array.missing_i pref (((i - 1) * W) + (j - 1)) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH2 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH7 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1))) (PreH22 : (P082ColumnProgress n k j i dl pl)) (PreH23 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((dp + ((((i - 2) * W) + (j - 1)) * sizeof(INT64)))) # Int64 |-> ((Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))))
  ** (int64Array.missing_i dp (((i - 2) * W) + (j - 1)) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((pref + ((((i - 1) * W) + k) * sizeof(INT64)))) # Int64 |-> ((Znth (((i - 1) * W) + k) pl (0 : Int))))
  ** (int64Array.missing_i pref (((i - 1) * W) + k) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH2 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((pref + ((((i - 1) * W) + k) * sizeof(INT64)))) # Int64 |-> ((Znth (((i - 1) * W) + k) pl (0 : Int))))
  ** (int64Array.missing_i pref (((i - 1) * W) + k) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH2 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH3 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i >= 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH9 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH14 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH16 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH17 : (i >= 3)) (PreH18 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH19 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : ((0 : Int) <= ((n + 1) * W))) (PreH29 : (((n + 1) * W) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1))) (PreH34 : (P082ColumnProgress n k j i dl pl)) (PreH35 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= (((i - 2) * W) + k)) ” &&
  “ ((((i - 2) * W) + k) < ((n + 1) * W)) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((dp + ((((i - 2) * W) + k) * sizeof(INT64)))) # Int64 |-> ((Znth (((i - 2) * W) + k) dl (0 : Int))))
  ** (int64Array.missing_i dp (((i - 2) * W) + k) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH6 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH7 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH8 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH9 : (i >= 3)) (PreH10 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH11 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH12 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH13 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH18 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH19 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH20 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH21 : (i >= 3)) (PreH22 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH23 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : ((0 : Int) <= ((n + 1) * W))) (PreH33 : (((n + 1) * W) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1))) (PreH38 : (P082ColumnProgress n k j i dl pl)) (PreH39 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + k)) ” &&
  “ ((((i - 2) * W) + k) < ((n + 1) * W)) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((dp + (((i * W) + j) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i dp ((i * W) + j) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH7 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH15 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : ((0 : Int) <= ((n + 1) * W))) (PreH25 : (((n + 1) * W) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1))) (PreH30 : (P082ColumnProgress n k j i dl pl)) (PreH31 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((dp + (((i * W) + j) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i dp ((i * W) + j) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH4 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH7 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH8 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH9 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH10 : (i >= 3)) (PreH11 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH12 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : ((0 : Int) <= ((n + 1) * W))) (PreH22 : (((n + 1) * W) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1))) (PreH27 : (P082ColumnProgress n k j i dl pl)) (PreH28 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j ≠ k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((dp + (((i * W) + j) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i dp ((i * W) + j) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * W) + j))) (PreH2 : (((i * W) + j) < ((n + 1) * W))) (PreH3 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH4 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH5 : (j ≠ k)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH8 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : ((0 : Int) <= ((n + 1) * W))) (PreH18 : (((n + 1) * W) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1))) (PreH23 : (P082ColumnProgress n k j i dl pl)) (PreH24 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j ≠ k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((dp + (((i * W) + j) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i dp ((i * W) + j) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + k)) ” &&
  “ ((((i - 2) * W) + k) < ((n + 1) * W)) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((pref + ((((i - 1) * W) + j) * sizeof(INT64)))) # Int64 |-> ((Znth (((i - 1) * W) + j) pl (0 : Int))))
  ** (int64Array.missing_i pref (((i - 1) * W) + j) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + k)) ” &&
  “ ((((i - 2) * W) + k) < ((n + 1) * W)) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((dp + (((i * W) + j) * sizeof(INT64)))) # Int64 |-> ((Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))))
  ** (int64Array.missing_i dp ((i * W) + j) (0 : Int) ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : ((0 : Int) <= (((i - 2) * W) + k))) (PreH8 : ((((i - 2) * W) + k) < ((n + 1) * W))) (PreH9 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH10 : ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH11 : (i >= 3)) (PreH12 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH13 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH14 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH15 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH20 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH21 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH22 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH23 : (i >= 3)) (PreH24 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH25 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : ((0 : Int) <= ((n + 1) * W))) (PreH35 : (((n + 1) * W) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1))) (PreH40 : (P082ColumnProgress n k j i dl pl)) (PreH41 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + k)) ” &&
  “ ((((i - 2) * W) + k) < ((n + 1) * W)) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((pref + (((i * W) + j) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pref ((i * W) + j) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) + (Znth (((i - 1) * W) + k) pl (0 : Int))) - (Znth (((i - 2) * W) + k) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((pref + ((((i - 1) * W) + j) * sizeof(INT64)))) # Int64 |-> ((Znth (((i - 1) * W) + j) pl (0 : Int))))
  ** (int64Array.missing_i pref (((i - 1) * W) + j) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((dp + (((i * W) + j) * sizeof(INT64)))) # Int64 |-> ((Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))))
  ** (int64Array.missing_i dp ((i * W) + j) (0 : Int) ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= (((i - 1) * W) + k))) (PreH9 : ((((i - 1) * W) + k) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH17 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : ((0 : Int) <= ((n + 1) * W))) (PreH27 : (((n + 1) * W) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1))) (PreH32 : (P082ColumnProgress n k j i dl pl)) (PreH33 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + k)) ” &&
  “ ((((i - 1) * W) + k) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (j = k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((pref + (((i * W) + j) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pref ((i * W) + j) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) + (Znth (((i - 1) * W) + k) pl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j ≠ k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((pref + ((((i - 1) * W) + j) * sizeof(INT64)))) # Int64 |-> ((Znth (((i - 1) * W) + j) pl (0 : Int))))
  ** (int64Array.missing_i pref (((i - 1) * W) + j) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j ≠ k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((dp + (((i * W) + j) * sizeof(INT64)))) # Int64 |-> ((Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))))
  ** (int64Array.missing_i dp ((i * W) + j) (0 : Int) ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807)) (PreH6 : (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : ((0 : Int) <= (((i - 2) * W) + (j - 1)))) (PreH9 : ((((i - 2) * W) + (j - 1)) < ((n + 1) * W))) (PreH10 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH11 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH12 : (i >= 3)) (PreH13 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH14 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : ((0 : Int) <= ((n + 1) * W))) (PreH24 : (((n + 1) * W) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1))) (PreH29 : (P082ColumnProgress n k j i dl pl)) (PreH30 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j ≠ k) ” &&
  “ ((0 : Int) <= (((i - 2) * W) + (j - 1))) ” &&
  “ ((((i - 2) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (i >= 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((pref + (((i * W) + j) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pref ((i * W) + j) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) - (Znth (((i - 2) * W) + (j - 1)) dl (0 : Int))) 998244353) + 998244353) 998244353)) (dl)))

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j ≠ k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((pref + ((((i - 1) * W) + j) * sizeof(INT64)))) # Int64 |-> ((Znth (((i - 1) * W) + j) pl (0 : Int))))
  ** (int64Array.missing_i pref (((i - 1) * W) + j) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full pref ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j ≠ k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((dp + (((i * W) + j) * sizeof(INT64)))) # Int64 |-> ((Znth ((i * W) + j) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)) (0 : Int))))
  ** (int64Array.missing_i dp ((i * W) + j) (0 : Int) ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (i : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * W) + j))) (PreH2 : ((((i - 1) * W) + j) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= ((i * W) + j))) (PreH4 : (((i * W) + j) < ((n + 1) * W))) (PreH5 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (j ≠ k)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= (((i - 1) * W) + (j - 1)))) (PreH10 : ((((i - 1) * W) + (j - 1)) < ((n + 1) * W))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : ((0 : Int) <= ((n + 1) * W))) (PreH20 : (((n + 1) * W) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1))) (PreH25 : (P082ColumnProgress n k j i dl pl)) (PreH26 : (P082SemanticProgress n k j i dl pl)) ,
  (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((i - 1) * W) + j)) ” &&
  “ ((((i - 1) * W) + j) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((i * W) + j)) ” &&
  “ (((i * W) + j) < ((n + 1) * W)) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j ≠ k) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (((i - 1) * W) + (j - 1))) ” &&
  “ ((((i - 1) * W) + (j - 1)) < ((n + 1) * W)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= k) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (P082ColumnProgress n k j i dl pl) ” &&
  “ (P082SemanticProgress n k j i dl pl) ”
  &&  (((pref + (((i * W) + j) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pref ((i * W) + j) (0 : Int) ((n + 1) * W) pl)
  ** (int64Array.full dp ((n + 1) * W) ((@replace_Znth Int) (((i * W) + j)) ((Z.rem ((Z.rem (Znth (((i - 1) * W) + (j - 1)) pl (0 : Int)) 998244353) + 998244353) 998244353)) (dl)))

noncomputable def solver_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= ((n * W) + k))) (PreH2 : (((n * W) + k) < ((n + 1) * W))) (PreH3 : (j > k)) (PreH4 : (W = (k + 1))) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= k)) (PreH8 : (k <= (Zmin (n) (10)))) (PreH9 : ((0 : Int) <= ((n + 1) * W))) (PreH10 : (((n + 1) * W) <= UINT_MAX)) (PreH11 : (2 <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (P082ColumnsState n k j dl pl)) (PreH14 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= ((n * W) + k)) ” &&
  “ (((n * W) + k) < ((n + 1) * W)) ” &&
  “ (j > k) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= (k + 1)) ” &&
  “ (P082ColumnsState n k j dl pl) ” &&
  “ (P082SemanticColumns n k j dl pl) ”
  &&  (((dp + (((n * W) + k) * sizeof(INT64)))) # Int64 |-> ((Znth ((n * W) + k) dl (0 : Int))))
  ** (int64Array.missing_i dp ((n * W) + k) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((n - 2) * W) + (k - 1))) ” &&
  “ ((((n - 2) * W) + (k - 1)) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((n - 2) * W) + k)) ” &&
  “ ((((n - 2) * W) + k) < ((n + 1) * W)) ” &&
  “ ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (n >= 2) ” &&
  “ ((0 : Int) <= ((n * W) + k)) ” &&
  “ (((n * W) + k) < ((n + 1) * W)) ” &&
  “ (j > k) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= (k + 1)) ” &&
  “ (P082ColumnsState n k j dl pl) ” &&
  “ (P082SemanticColumns n k j dl pl) ”
  &&  (((dp + ((((n - 2) * W) + (k - 1)) * sizeof(INT64)))) # Int64 |-> ((Znth (((n - 2) * W) + (k - 1)) dl (0 : Int))))
  ** (int64Array.missing_i dp (((n - 2) * W) + (k - 1)) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (j : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : ((0 : Int) <= (((n - 2) * W) + (k - 1)))) (PreH2 : ((((n - 2) * W) + (k - 1)) < ((n + 1) * W))) (PreH3 : ((0 : Int) <= (((n - 2) * W) + k))) (PreH4 : ((((n - 2) * W) + k) < ((n + 1) * W))) (PreH5 : ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807)) (PreH6 : ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808))) (PreH7 : (n >= 2)) (PreH8 : ((0 : Int) <= ((n * W) + k))) (PreH9 : (((n * W) + k) < ((n + 1) * W))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : ((0 : Int) <= ((n + 1) * W))) (PreH17 : (((n + 1) * W) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1))) (PreH20 : (P082ColumnsState n k j dl pl)) (PreH21 : (P082SemanticColumns n k j dl pl)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ ((0 : Int) <= (((n - 2) * W) + (k - 1))) ” &&
  “ ((((n - 2) * W) + (k - 1)) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((n - 2) * W) + k)) ” &&
  “ ((((n - 2) * W) + k) < ((n + 1) * W)) ” &&
  “ ((Znth ((n * W) + k) dl (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((n * W) + k) dl (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (n >= 2) ” &&
  “ ((0 : Int) <= ((n * W) + k)) ” &&
  “ (((n * W) + k) < ((n + 1) * W)) ” &&
  “ (j > k) ” &&
  “ (W = (k + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= (Zmin (n) (10))) ” &&
  “ ((0 : Int) <= ((n + 1) * W)) ” &&
  “ (((n + 1) * W) <= UINT_MAX) ” &&
  “ (2 <= j) ” &&
  “ (j <= (k + 1)) ” &&
  “ (P082ColumnsState n k j dl pl) ” &&
  “ (P082SemanticColumns n k j dl pl) ”
  &&  (((dp + ((((n - 2) * W) + k) * sizeof(INT64)))) # Int64 |-> ((Znth (((n - 2) * W) + k) dl (0 : Int))))
  ** (int64Array.missing_i dp (((n - 2) * W) + k) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (ans : Int) (dp : Int) (pref : Int) ,
forall (PreH1 : (W = (k + 1))) (PreH2 : (P082FinalValue n k dl ans)) ,
  (int64Array.full dp ((n + 1) * W) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (W = (k + 1)) ” &&
  “ (P082FinalValue n k dl ans) ”
  &&  (int64Array.full dp ((n + 1) * (k + 1)) dl)
  ** (int64Array.full pref ((n + 1) * W) pl)

noncomputable def solver_partial_solve_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (k : Int) (dl : (List Int)) (pl : (List Int)) (W : Int) (ans : Int) (pref : Int) ,
forall (PreH1 : (W = (k + 1))) (PreH2 : (P082FinalValue n k dl ans)) ,
  (int64Array.full pref ((n + 1) * W) pl)
|--
  “ (W = (k + 1)) ” &&
  “ (P082FinalValue n k dl ans) ”
  &&  (int64Array.full pref ((n + 1) * (k + 1)) pl)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_safety_wit_40 : solver_safety_wit_40 (programVariables := programVariables)
  proof_of_solver_safety_wit_41 : solver_safety_wit_41 (programVariables := programVariables)
  proof_of_solver_safety_wit_43 : solver_safety_wit_43 (programVariables := programVariables)
  proof_of_solver_safety_wit_44 : solver_safety_wit_44 (programVariables := programVariables)
  proof_of_solver_safety_wit_45 : solver_safety_wit_45 (programVariables := programVariables)
  proof_of_solver_safety_wit_47 : solver_safety_wit_47 (programVariables := programVariables)
  proof_of_solver_safety_wit_48 : solver_safety_wit_48 (programVariables := programVariables)
  proof_of_solver_safety_wit_49 : solver_safety_wit_49 (programVariables := programVariables)
  proof_of_solver_safety_wit_50 : solver_safety_wit_50 (programVariables := programVariables)
  proof_of_solver_safety_wit_51 : solver_safety_wit_51 (programVariables := programVariables)
  proof_of_solver_safety_wit_53 : solver_safety_wit_53 (programVariables := programVariables)
  proof_of_solver_safety_wit_54 : solver_safety_wit_54 (programVariables := programVariables)
  proof_of_solver_safety_wit_55 : solver_safety_wit_55 (programVariables := programVariables)
  proof_of_solver_safety_wit_56 : solver_safety_wit_56 (programVariables := programVariables)
  proof_of_solver_safety_wit_57 : solver_safety_wit_57 (programVariables := programVariables)
  proof_of_solver_safety_wit_59 : solver_safety_wit_59 (programVariables := programVariables)
  proof_of_solver_safety_wit_60 : solver_safety_wit_60 (programVariables := programVariables)
  proof_of_solver_safety_wit_61 : solver_safety_wit_61 (programVariables := programVariables)
  proof_of_solver_safety_wit_62 : solver_safety_wit_62 (programVariables := programVariables)
  proof_of_solver_safety_wit_63 : solver_safety_wit_63 (programVariables := programVariables)
  proof_of_solver_safety_wit_65 : solver_safety_wit_65 (programVariables := programVariables)
  proof_of_solver_safety_wit_66 : solver_safety_wit_66 (programVariables := programVariables)
  proof_of_solver_safety_wit_67 : solver_safety_wit_67 (programVariables := programVariables)
  proof_of_solver_safety_wit_68 : solver_safety_wit_68 (programVariables := programVariables)
  proof_of_solver_safety_wit_69 : solver_safety_wit_69 (programVariables := programVariables)
  proof_of_solver_safety_wit_71 : solver_safety_wit_71 (programVariables := programVariables)
  proof_of_solver_safety_wit_72 : solver_safety_wit_72 (programVariables := programVariables)
  proof_of_solver_safety_wit_73 : solver_safety_wit_73 (programVariables := programVariables)
  proof_of_solver_safety_wit_74 : solver_safety_wit_74 (programVariables := programVariables)
  proof_of_solver_safety_wit_76 : solver_safety_wit_76 (programVariables := programVariables)
  proof_of_solver_safety_wit_77 : solver_safety_wit_77 (programVariables := programVariables)
  proof_of_solver_safety_wit_78 : solver_safety_wit_78 (programVariables := programVariables)
  proof_of_solver_safety_wit_79 : solver_safety_wit_79 (programVariables := programVariables)
  proof_of_solver_safety_wit_81 : solver_safety_wit_81 (programVariables := programVariables)
  proof_of_solver_safety_wit_82 : solver_safety_wit_82 (programVariables := programVariables)
  proof_of_solver_safety_wit_83 : solver_safety_wit_83 (programVariables := programVariables)
  proof_of_solver_safety_wit_84 : solver_safety_wit_84 (programVariables := programVariables)
  proof_of_solver_safety_wit_86 : solver_safety_wit_86 (programVariables := programVariables)
  proof_of_solver_safety_wit_87 : solver_safety_wit_87 (programVariables := programVariables)
  proof_of_solver_safety_wit_88 : solver_safety_wit_88 (programVariables := programVariables)
  proof_of_solver_safety_wit_89 : solver_safety_wit_89 (programVariables := programVariables)
  proof_of_solver_safety_wit_90 : solver_safety_wit_90 (programVariables := programVariables)
  proof_of_solver_safety_wit_91 : solver_safety_wit_91 (programVariables := programVariables)
  proof_of_solver_safety_wit_92 : solver_safety_wit_92 (programVariables := programVariables)
  proof_of_solver_safety_wit_93 : solver_safety_wit_93 (programVariables := programVariables)
  proof_of_solver_safety_wit_94 : solver_safety_wit_94 (programVariables := programVariables)
  proof_of_solver_safety_wit_95 : solver_safety_wit_95 (programVariables := programVariables)
  proof_of_solver_safety_wit_96 : solver_safety_wit_96 (programVariables := programVariables)
  proof_of_solver_safety_wit_97 : solver_safety_wit_97 (programVariables := programVariables)
  proof_of_solver_safety_wit_98 : solver_safety_wit_98 (programVariables := programVariables)
  proof_of_solver_safety_wit_99 : solver_safety_wit_99 (programVariables := programVariables)
  proof_of_solver_safety_wit_100 : solver_safety_wit_100 (programVariables := programVariables)
  proof_of_solver_safety_wit_101 : solver_safety_wit_101 (programVariables := programVariables)
  proof_of_solver_safety_wit_103 : solver_safety_wit_103 (programVariables := programVariables)
  proof_of_solver_safety_wit_105 : solver_safety_wit_105 (programVariables := programVariables)
  proof_of_solver_safety_wit_106 : solver_safety_wit_106 (programVariables := programVariables)
  proof_of_solver_safety_wit_107 : solver_safety_wit_107 (programVariables := programVariables)
  proof_of_solver_safety_wit_108 : solver_safety_wit_108 (programVariables := programVariables)
  proof_of_solver_safety_wit_109 : solver_safety_wit_109 (programVariables := programVariables)
  proof_of_solver_safety_wit_110 : solver_safety_wit_110 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_42 : solver_safety_wit_42 (programVariables := programVariables)
  proof_of_solver_safety_wit_46 : solver_safety_wit_46 (programVariables := programVariables)
  proof_of_solver_safety_wit_52 : solver_safety_wit_52 (programVariables := programVariables)
  proof_of_solver_safety_wit_58 : solver_safety_wit_58 (programVariables := programVariables)
  proof_of_solver_safety_wit_64 : solver_safety_wit_64 (programVariables := programVariables)
  proof_of_solver_safety_wit_70 : solver_safety_wit_70 (programVariables := programVariables)
  proof_of_solver_safety_wit_75 : solver_safety_wit_75 (programVariables := programVariables)
  proof_of_solver_safety_wit_80 : solver_safety_wit_80 (programVariables := programVariables)
  proof_of_solver_safety_wit_85 : solver_safety_wit_85 (programVariables := programVariables)
  proof_of_solver_safety_wit_102 : solver_safety_wit_102 (programVariables := programVariables)
  proof_of_solver_safety_wit_104 : solver_safety_wit_104 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_4 : solver_entail_wit_10_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_3 : solver_entail_wit_11_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_4 : solver_entail_wit_11_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_4 : solver_entail_wit_12_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_13 : solver_entail_wit_13 (programVariables := programVariables)
  proof_of_solver_entail_wit_14 : solver_entail_wit_14 (programVariables := programVariables)
  proof_of_solver_entail_wit_15 : solver_entail_wit_15 (programVariables := programVariables)
  proof_of_solver_entail_wit_16 : solver_entail_wit_16 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_goal
