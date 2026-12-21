import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P035_807B_t_shirt_hunt_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def wins_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) ,
forall (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : ((0 : Int) <= score)) (PreH4 : (score <= INT_MAX)) ,
  ((( &( "z" ) )) # Int |->_)
  ** ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ (((Z.quot score 50) ≠ (INT_MIN)) ∨ (475 ≠ (-1))) ” &&
  “ (475 ≠ (0 : Int)) ”

noncomputable def wins_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) ,
forall (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : ((0 : Int) <= score)) (PreH4 : (score <= INT_MAX)) ,
  ((( &( "z" ) )) # Int |->_)
  ** ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ ((score ≠ (INT_MIN)) ∨ (50 ≠ (-1))) ” &&
  “ (50 ≠ (0 : Int)) ”

noncomputable def wins_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) ,
forall (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : ((0 : Int) <= score)) (PreH4 : (score <= INT_MAX)) ,
  ((( &( "z" ) )) # Int |->_)
  ** ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ (50 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 50) ”

noncomputable def wins_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) ,
forall (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : ((0 : Int) <= score)) (PreH4 : (score <= INT_MAX)) ,
  ((( &( "z" ) )) # Int |->_)
  ** ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ (475 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 475) ”

noncomputable def wins_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) ,
forall (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : ((0 : Int) <= score)) (PreH4 : (score <= INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "z" ) )) # Int |-> ((Z.rem (Z.quot score 50) 475)))
  ** ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def wins_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : ((0 : Int) <= score)) (PreH4 : (score <= INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= 25)) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z < 475)) (PreH9 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> (z))
|--
  “ (25 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 25) ”

noncomputable def wins_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> (z))
|--
  “ ((((z * 96) + 42) ≠ (INT_MIN)) ∨ (475 ≠ (-1))) ” &&
  “ (475 ≠ (0 : Int)) ”

noncomputable def wins_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> (z))
|--
  “ (((z * 96) + 42) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((z * 96) + 42)) ”

noncomputable def wins_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> (z))
|--
  “ ((z * 96) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (z * 96)) ”

noncomputable def wins_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> (z))
|--
  “ (96 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 96) ”

noncomputable def wins_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> (z))
|--
  “ (42 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 42) ”

noncomputable def wins_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> (z))
|--
  “ (475 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 475) ”

noncomputable def wins_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> ((Z.rem ((z * 96) + 42) 475)))
|--
  “ (((Z.rem ((z * 96) + 42) 475) + 26) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.rem ((z * 96) + 42) 475) + 26)) ”
) ∨
(
forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> ((Z.rem ((z * 96) + 42) 475)))
|--
  “ (((Z.rem ((z * 96) + 42) 475) + 26) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.rem ((z * 96) + 42) 475) + 26)) ”
)

noncomputable def wins_safety_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> ((Z.rem ((z * 96) + 42) 475)))
|--
  “ (((Z.rem ((z * 96) + 42) 475) + 26) <= INT_MAX) ”

noncomputable def wins_safety_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> ((Z.rem ((z * 96) + 42) 475)))
|--
  “ ((INT_MIN) <= ((Z.rem ((z * 96) + 42) 475) + 26)) ”

noncomputable def wins_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> ((Z.rem ((z * 96) + 42) 475)))
|--
  “ (26 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 26) ”

noncomputable def wins_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (((Z.rem ((z * 96) + 42) 475) + 26) = place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : ((0 : Int) <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 25)) (PreH9 : ((0 : Int) <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> ((Z.rem ((z * 96) + 42) 475)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def wins_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (((Z.rem ((z * 96) + 42) 475) + 26) ≠ place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : ((0 : Int) <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 25)) (PreH9 : ((0 : Int) <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> ((Z.rem ((z * 96) + 42) 475)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def wins_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (((Z.rem ((z * 96) + 42) 475) + 26) ≠ place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : ((0 : Int) <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 25)) (PreH9 : ((0 : Int) <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "z" ) )) # Int |-> ((Z.rem ((z * 96) + 42) 475)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def wins_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i >= 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  ((( &( "place" ) )) # Int |-> (place))
  ** ((( &( "score" ) )) # Int |-> (score))
  ** ((( &( "z" ) )) # Int |-> (z))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def wins_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (place : Int) (score : Int) ,
forall (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : ((0 : Int) <= score)) (PreH4 : (score <= INT_MAX)) ,
  TT && emp 
|--
  “ (26 <= place) ” &&
  “ (place <= 500) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 25) ” &&
  “ ((0 : Int) <= (Z.rem (Z.quot score 50) 475)) ” &&
  “ ((Z.rem (Z.quot score 50) 475) < 475) ” &&
  “ (ShirtScanState score place (0 : Int) (Z.rem (Z.quot score 50) 475)) ”
  &&  emp
) ∨
(
forall (place : Int) (score : Int) ,
forall (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : ((0 : Int) <= score)) (PreH4 : (score <= INT_MAX)) ,
  TT && emp 
|--
  “ (ShirtScanState score place (0 : Int) (Z.rem (Z.quot score 50) 475)) ” &&
  “ ((Z.rem (Z.quot score 50) 475) < 475) ” &&
  “ ((0 : Int) <= (Z.rem (Z.quot score 50) 475)) ”
  &&  emp
)

noncomputable def wins_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) ,
forall (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : ((0 : Int) <= score)) (PreH4 : (score <= INT_MAX)) ,
  (ShirtScanState score place (0 : Int) (Z.rem (Z.quot score 50) 475))

noncomputable def wins_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) ,
forall (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : ((0 : Int) <= score)) (PreH4 : (score <= INT_MAX)) ,
  ((Z.rem (Z.quot score 50) 475) < 475)

noncomputable def wins_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) ,
forall (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : ((0 : Int) <= score)) (PreH4 : (score <= INT_MAX)) ,
  ((0 : Int) <= (Z.rem (Z.quot score 50) 475))

noncomputable def wins_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (((Z.rem ((z * 96) + 42) 475) + 26) ≠ place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : ((0 : Int) <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 25)) (PreH9 : ((0 : Int) <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z)) ,
  TT && emp 
|--
  “ (26 <= place) ” &&
  “ (place <= 500) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 25) ” &&
  “ ((0 : Int) <= (Z.rem ((z * 96) + 42) 475)) ” &&
  “ ((Z.rem ((z * 96) + 42) 475) < 475) ” &&
  “ (ShirtScanState score place (i + 1) (Z.rem ((z * 96) + 42) 475)) ”
  &&  emp
) ∨
(
forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (((Z.rem ((z * 96) + 42) 475) + 26) ≠ place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : ((0 : Int) <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 25)) (PreH9 : ((0 : Int) <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z)) ,
  TT && emp 
|--
  “ (ShirtScanState score place (i + 1) (Z.rem ((z * 96) + 42) 475)) ” &&
  “ ((Z.rem ((z * 96) + 42) 475) < 475) ” &&
  “ ((0 : Int) <= (Z.rem ((z * 96) + 42) 475)) ”
  &&  emp
)

noncomputable def wins_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (((Z.rem ((z * 96) + 42) 475) + 26) ≠ place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : ((0 : Int) <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 25)) (PreH9 : ((0 : Int) <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z)) ,
  (ShirtScanState score place (i + 1) (Z.rem ((z * 96) + 42) 475))

noncomputable def wins_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (((Z.rem ((z * 96) + 42) 475) + 26) ≠ place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : ((0 : Int) <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 25)) (PreH9 : ((0 : Int) <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z)) ,
  ((Z.rem ((z * 96) + 42) 475) < 475)

noncomputable def wins_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (((Z.rem ((z * 96) + 42) 475) + 26) ≠ place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : ((0 : Int) <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 25)) (PreH9 : ((0 : Int) <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z)) ,
  ((0 : Int) <= (Z.rem ((z * 96) + 42) 475))

noncomputable def wins_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i >= 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (NoShirtSelection score place) ”
  &&  emp
) ∨
(
forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i >= 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  TT && emp 
|--
  “ (NoShirtSelection score place) ”
  &&  emp
)

noncomputable def wins_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (i >= 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : ((0 : Int) <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 25)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z)) ,
  (NoShirtSelection score place)

noncomputable def wins_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (((Z.rem ((z * 96) + 42) 475) + 26) = place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : ((0 : Int) <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 25)) (PreH9 : ((0 : Int) <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z)) ,
  TT && emp 
|--
  “ (1 = 1) ” &&
  “ (ShirtSelection score place) ”
  &&  emp
) ∨
(
forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (((Z.rem ((z * 96) + 42) 475) + 26) = place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : ((0 : Int) <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 25)) (PreH9 : ((0 : Int) <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z)) ,
  TT && emp 
|--
  “ (ShirtSelection score ((Z.rem ((z * 96) + 42) 475) + 26)) ”
  &&  emp
)

noncomputable def wins_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (place : Int) (score : Int) (i : Int) (z : Int) ,
forall (PreH1 : (((Z.rem ((z * 96) + 42) 475) + 26) = place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : ((0 : Int) <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 25)) (PreH9 : ((0 : Int) <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z)) ,
  (ShirtSelection score ((Z.rem ((z * 96) + 42) 475) + 26))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) (PreH7 : ((0 : Int) <= (score - y))) (PreH8 : ((score - y) <= 49)) (PreH9 : (AlignmentSearch x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ (((score - x) ≠ (INT_MIN)) ∨ (50 ≠ (-1))) ” &&
  “ (50 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) (PreH7 : ((0 : Int) <= (score - y))) (PreH8 : ((score - y) <= 49)) (PreH9 : (AlignmentSearch x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ ((score - x) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (score - x)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) (PreH7 : ((0 : Int) <= (score - y))) (PreH8 : ((score - y) <= 49)) (PreH9 : (AlignmentSearch x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ (50 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 50) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) (PreH7 : ((0 : Int) <= (score - y))) (PreH8 : ((score - y) <= 49)) (PreH9 : (AlignmentSearch x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : ((Z.rem (score - x) 50) ≠ (0 : Int))) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y)) (PreH8 : ((0 : Int) <= (score - y))) (PreH9 : ((score - y) <= 49)) (PreH10 : (AlignmentSearch x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ ((score + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (score + 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : ((Z.rem (score - x) 50) ≠ (0 : Int))) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y)) (PreH8 : ((0 : Int) <= (score - y))) (PreH9 : ((score - y) <= 49)) (PreH10 : (AlignmentSearch x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = 1)) (PreH3 : (ShirtSelection score p)) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y)) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475)))) (PreH12 : (CandidateSearch p x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ False ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (NoShirtSelection score p)) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y)) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475)))) (PreH12 : (CandidateSearch p x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ False ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) (PreH7 : (y <= score)) (PreH8 : (score < (x + (50 * 475)))) (PreH9 : (score <= (INT_MAX - 50))) (PreH10 : (CandidateSearch p x y score)) (PreH11 : (NoShirtSelection score p)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ ((score + 50) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (score + 50)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) (PreH7 : (y <= score)) (PreH8 : (score < (x + (50 * 475)))) (PreH9 : (score <= (INT_MAX - 50))) (PreH10 : (CandidateSearch p x y score)) (PreH11 : (NoShirtSelection score p)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ (50 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 50) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (score <= x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (FirstWinningCandidate p x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (FirstWinningCandidate p x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ ((((score - x) + 99) ≠ (INT_MIN)) ∨ (100 ≠ (-1))) ” &&
  “ (100 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (FirstWinningCandidate p x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ (((score - x) + 99) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((score - x) + 99)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (FirstWinningCandidate p x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ ((score - x) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (score - x)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (FirstWinningCandidate p x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ (99 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 99) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (FirstWinningCandidate p x y score)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "score" ) )) # Int |-> (score))
|--
  “ (100 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 100) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (p : Int) (x : Int) (y : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) ,
  TT && emp 
|--
  “ (26 <= p) ” &&
  “ (p <= 500) ” &&
  “ (1 <= y) ” &&
  “ (y <= x) ” &&
  “ (x <= 20000) ” &&
  “ (Pre p x y) ” &&
  “ ((0 : Int) <= (y - y)) ” &&
  “ ((y - y) <= 49) ” &&
  “ (AlignmentSearch x y y) ”
  &&  emp
) ∨
(
forall (p : Int) (x : Int) (y : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) ,
  TT && emp 
|--
  “ (AlignmentSearch x y y) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) ,
  (AlignmentSearch x y y)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : ((Z.rem (score - x) 50) ≠ (0 : Int))) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y)) (PreH8 : ((0 : Int) <= (score - y))) (PreH9 : ((score - y) <= 49)) (PreH10 : (AlignmentSearch x y score)) ,
  TT && emp 
|--
  “ (26 <= p) ” &&
  “ (p <= 500) ” &&
  “ (1 <= y) ” &&
  “ (y <= x) ” &&
  “ (x <= 20000) ” &&
  “ (Pre p x y) ” &&
  “ ((0 : Int) <= ((score + 1) - y)) ” &&
  “ (((score + 1) - y) <= 49) ” &&
  “ (AlignmentSearch x y (score + 1)) ”
  &&  emp
) ∨
(
forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : ((Z.rem (score - x) 50) ≠ (0 : Int))) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y)) (PreH8 : ((0 : Int) <= (score - y))) (PreH9 : ((score - y) <= 49)) (PreH10 : (AlignmentSearch x y score)) ,
  TT && emp 
|--
  “ (AlignmentSearch x y (score + 1)) ” &&
  “ (((score + 1) - y) <= 49) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : ((Z.rem (score - x) 50) ≠ (0 : Int))) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y)) (PreH8 : ((0 : Int) <= (score - y))) (PreH9 : ((score - y) <= 49)) (PreH10 : (AlignmentSearch x y score)) ,
  (AlignmentSearch x y (score + 1))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : ((Z.rem (score - x) 50) ≠ (0 : Int))) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y)) (PreH8 : ((0 : Int) <= (score - y))) (PreH9 : ((score - y) <= 49)) (PreH10 : (AlignmentSearch x y score)) ,
  (((score + 1) - y) <= 49)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : ((Z.rem (score - x) 50) = (0 : Int))) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y)) (PreH8 : ((0 : Int) <= (score - y))) (PreH9 : ((score - y) <= 49)) (PreH10 : (AlignmentSearch x y score)) ,
  TT && emp 
|--
  “ (26 <= p) ” &&
  “ (p <= 500) ” &&
  “ (1 <= y) ” &&
  “ (y <= x) ” &&
  “ (x <= 20000) ” &&
  “ (Pre p x y) ” &&
  “ (y <= score) ” &&
  “ (score <= (x + (50 * 475))) ” &&
  “ (CandidateSearch p x y score) ”
  &&  emp
) ∨
(
forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : ((Z.rem (score - x) 50) = (0 : Int))) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y)) (PreH8 : ((0 : Int) <= (score - y))) (PreH9 : ((score - y) <= 49)) (PreH10 : (AlignmentSearch x y score)) ,
  TT && emp 
|--
  “ (CandidateSearch p x y score) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : ((Z.rem (score - x) 50) = (0 : Int))) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y)) (PreH8 : ((0 : Int) <= (score - y))) (PreH9 : ((score - y) <= 49)) (PreH10 : (AlignmentSearch x y score)) ,
  (CandidateSearch p x y score)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (p : Int) (x : Int) (y : Int) (score : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (NoShirtSelection score p)) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y)) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475)))) (PreH12 : (CandidateSearch p x y score)) ,
  TT && emp 
|--
  “ (26 <= p) ” &&
  “ (p <= 500) ” &&
  “ (1 <= y) ” &&
  “ (y <= x) ” &&
  “ (x <= 20000) ” &&
  “ (Pre p x y) ” &&
  “ (y <= score) ” &&
  “ (score < (x + (50 * 475))) ” &&
  “ (score <= (INT_MAX - 50)) ” &&
  “ (CandidateSearch p x y score) ” &&
  “ (NoShirtSelection score p) ”
  &&  emp
) ∨
(
forall (p : Int) (x : Int) (y : Int) (score : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (NoShirtSelection score p)) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y)) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475)))) (PreH12 : (CandidateSearch p x y score)) ,
  TT && emp 
|--
  “ (score < (x + (50 * 475))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (NoShirtSelection score p)) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y)) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475)))) (PreH12 : (CandidateSearch p x y score)) ,
  (score < (x + (50 * 475)))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) (PreH7 : (y <= score)) (PreH8 : (score < (x + (50 * 475)))) (PreH9 : (score <= (INT_MAX - 50))) (PreH10 : (CandidateSearch p x y score)) (PreH11 : (NoShirtSelection score p)) ,
  TT && emp 
|--
  “ (26 <= p) ” &&
  “ (p <= 500) ” &&
  “ (1 <= y) ” &&
  “ (y <= x) ” &&
  “ (x <= 20000) ” &&
  “ (Pre p x y) ” &&
  “ (y <= (score + 50)) ” &&
  “ ((score + 50) <= (x + (50 * 475))) ” &&
  “ (CandidateSearch p x y (score + 50)) ”
  &&  emp
) ∨
(
forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) (PreH7 : (y <= score)) (PreH8 : (score < (x + (50 * 475)))) (PreH9 : (score <= (INT_MAX - 50))) (PreH10 : (CandidateSearch p x y score)) (PreH11 : (NoShirtSelection score p)) ,
  TT && emp 
|--
  “ (CandidateSearch p x y (score + 50)) ” &&
  “ ((score + 50) <= (x + (50 * 475))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) (PreH7 : (y <= score)) (PreH8 : (score < (x + (50 * 475)))) (PreH9 : (score <= (INT_MAX - 50))) (PreH10 : (CandidateSearch p x y score)) (PreH11 : (NoShirtSelection score p)) ,
  (CandidateSearch p x y (score + 50))

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) (PreH7 : (y <= score)) (PreH8 : (score < (x + (50 * 475)))) (PreH9 : (score <= (INT_MAX - 50))) (PreH10 : (CandidateSearch p x y score)) (PreH11 : (NoShirtSelection score p)) ,
  ((score + 50) <= (x + (50 * 475)))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (p : Int) (x : Int) (y : Int) (score : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = 1)) (PreH3 : (ShirtSelection score p)) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y)) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475)))) (PreH12 : (CandidateSearch p x y score)) ,
  TT && emp 
|--
  “ (26 <= p) ” &&
  “ (p <= 500) ” &&
  “ (1 <= y) ” &&
  “ (y <= x) ” &&
  “ (x <= 20000) ” &&
  “ (y <= score) ” &&
  “ (score <= (x + (50 * 475))) ” &&
  “ (FirstWinningCandidate p x y score) ”
  &&  emp
) ∨
(
forall (p : Int) (x : Int) (y : Int) (score : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = 1)) (PreH3 : (ShirtSelection score p)) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y)) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475)))) (PreH12 : (CandidateSearch p x y score)) ,
  TT && emp 
|--
  “ (FirstWinningCandidate p x y score) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = 1)) (PreH3 : (ShirtSelection score p)) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y)) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475)))) (PreH12 : (CandidateSearch p x y score)) ,
  (FirstWinningCandidate p x y score)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (score <= x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (FirstWinningCandidate p x y score)) ,
  TT && emp 
|--
  “ (Spec p x y (0 : Int)) ”
  &&  emp
) ∨
(
forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (score <= x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (FirstWinningCandidate p x y score)) ,
  TT && emp 
|--
  “ (Spec p x y (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (score <= x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (FirstWinningCandidate p x y score)) ,
  (Spec p x y (0 : Int))

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (FirstWinningCandidate p x y score)) ,
  TT && emp 
|--
  “ (Spec p x y (Z.quot ((score - x) + 99) 100)) ”
  &&  emp
) ∨
(
forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (FirstWinningCandidate p x y score)) ,
  TT && emp 
|--
  “ (Spec p x y (Z.quot ((score - x) + 99) 100)) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (FirstWinningCandidate p x y score)) ,
  (Spec p x y (Z.quot ((score - x) + 99) 100))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (x : Int) (y : Int) (score : Int) ,
forall (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475)))) (PreH9 : (CandidateSearch p x y score)) ,
  TT && emp 
|--
  “ (26 <= p) ” &&
  “ (p <= 500) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= INT_MAX) ” &&
  “ (26 <= p) ” &&
  “ (p <= 500) ” &&
  “ (1 <= y) ” &&
  “ (y <= x) ” &&
  “ (x <= 20000) ” &&
  “ (Pre p x y) ” &&
  “ (y <= score) ” &&
  “ (score <= (x + (50 * 475))) ” &&
  “ (CandidateSearch p x y score) ”
  &&  emp


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_wins_safety_wit_1 : wins_safety_wit_1 (programVariables := programVariables)
  proof_of_wins_safety_wit_2 : wins_safety_wit_2 (programVariables := programVariables)
  proof_of_wins_safety_wit_3 : wins_safety_wit_3 (programVariables := programVariables)
  proof_of_wins_safety_wit_4 : wins_safety_wit_4 (programVariables := programVariables)
  proof_of_wins_safety_wit_5 : wins_safety_wit_5 (programVariables := programVariables)
  proof_of_wins_safety_wit_6 : wins_safety_wit_6 (programVariables := programVariables)
  proof_of_wins_safety_wit_7 : wins_safety_wit_7 (programVariables := programVariables)
  proof_of_wins_safety_wit_8 : wins_safety_wit_8 (programVariables := programVariables)
  proof_of_wins_safety_wit_9 : wins_safety_wit_9 (programVariables := programVariables)
  proof_of_wins_safety_wit_10 : wins_safety_wit_10 (programVariables := programVariables)
  proof_of_wins_safety_wit_11 : wins_safety_wit_11 (programVariables := programVariables)
  proof_of_wins_safety_wit_12 : wins_safety_wit_12 (programVariables := programVariables)
  proof_of_wins_safety_wit_14 : wins_safety_wit_14 (programVariables := programVariables)
  proof_of_wins_safety_wit_15 : wins_safety_wit_15 (programVariables := programVariables)
  proof_of_wins_safety_wit_16 : wins_safety_wit_16 (programVariables := programVariables)
  proof_of_wins_safety_wit_17 : wins_safety_wit_17 (programVariables := programVariables)
  proof_of_wins_safety_wit_18 : wins_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_wins_safety_wit_13 : wins_safety_wit_13 (programVariables := programVariables)
  proof_of_wins_entail_wit_1 : wins_entail_wit_1 (programVariables := programVariables)
  proof_of_wins_entail_wit_2 : wins_entail_wit_2 (programVariables := programVariables)
  proof_of_wins_return_wit_1 : wins_return_wit_1 (programVariables := programVariables)
  proof_of_wins_return_wit_2 : wins_return_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_goal
