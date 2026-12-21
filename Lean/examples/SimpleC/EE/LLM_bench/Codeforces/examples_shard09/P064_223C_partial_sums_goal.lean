import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P064_223C_partial_sums_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def power_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  ((( &( "r" ) )) # Int64 |->_)
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def power_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  ((( &( "r" ) )) # Int64 |-> (1))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ ((b ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def power_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  ((( &( "r" ) )) # Int64 |-> (1))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def power_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def power_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (((r * b_2) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def power_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ ((r * b_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (r * b_2)) ”

noncomputable def power_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def power_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 1000000007)))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (((b_2 * b_2) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def power_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 1000000007)))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ ((b_2 * b_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (b_2 * b_2)) ”

noncomputable def power_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 1000000007)))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def power_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (((b_2 * b_2) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def power_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ ((b_2 * b_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (b_2 * b_2)) ”

noncomputable def power_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def power_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> ((Z.rem (b_2 * b_2) 1000000007)))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 1000000007)))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ ((0 : Int) <= e_2) ” &&
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def power_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> ((Z.rem (b_2 * b_2) 1000000007)))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 1000000007)))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def power_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> ((Z.rem (b_2 * b_2) 1000000007)))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ ((0 : Int) <= e_2) ” &&
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def power_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> ((Z.rem (b_2 * b_2) 1000000007)))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def power_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  TT && emp 
|--
  “ ((0 : Int) <= b) ” &&
  “ (b < 1000000007) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e <= 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem b 1000000007)) ” &&
  “ ((Z.rem b 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < 1000000007) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e <= e) ” &&
  “ (PowerLoopState b e 1 (Z.rem b 1000000007) e) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  TT && emp 
|--
  “ (PowerLoopState b e 1 (Z.rem b 1000000007) e) ” &&
  “ ((Z.rem b 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem b 1000000007)) ”
  &&  emp
)

noncomputable def power_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  (PowerLoopState b e 1 (Z.rem b 1000000007) e)

noncomputable def power_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  ((Z.rem b 1000000007) < 1000000007)

noncomputable def power_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  ((0 : Int) <= (Z.rem b 1000000007))

noncomputable def power_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= b) ” &&
  “ (b < 1000000007) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e <= 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007)) ” &&
  “ ((Z.rem (b_2 * b_2) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (r * b_2) 1000000007)) ” &&
  “ ((Z.rem (r * b_2) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= e) ” &&
  “ (PowerLoopState b e (Z.rem (r * b_2) 1000000007) (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1)) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (PowerLoopState b e (Z.rem (r * b_2) 1000000007) (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= e) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.rem (r * b_2) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (r * b_2) 1000000007)) ” &&
  “ ((Z.rem (b_2 * b_2) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007)) ”
  &&  emp
)

noncomputable def power_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  (PowerLoopState b e (Z.rem (r * b_2) 1000000007) (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1))

noncomputable def power_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.shiftr e_2 1) <= e)

noncomputable def power_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr e_2 1))

noncomputable def power_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.rem (r * b_2) 1000000007) < 1000000007)

noncomputable def power_entail_wit_2_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem (r * b_2) 1000000007))

noncomputable def power_entail_wit_2_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.rem (b_2 * b_2) 1000000007) < 1000000007)

noncomputable def power_entail_wit_2_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007))

noncomputable def power_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= b) ” &&
  “ (b < 1000000007) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e <= 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007)) ” &&
  “ ((Z.rem (b_2 * b_2) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < 1000000007) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= e) ” &&
  “ (PowerLoopState b e r (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1)) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (PowerLoopState b e r (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= e) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.rem (b_2 * b_2) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007)) ”
  &&  emp
)

noncomputable def power_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  (PowerLoopState b e r (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1))

noncomputable def power_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((Z.shiftr e_2 1) <= e)

noncomputable def power_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr e_2 1))

noncomputable def power_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((Z.rem (b_2 * b_2) 1000000007) < 1000000007)

noncomputable def power_entail_wit_2_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007))

noncomputable def power_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 = (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= r) ” &&
  “ (r < 1000000007) ” &&
  “ (ModPower b e r) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (ModPower b e r) ”
  &&  emp
)

noncomputable def power_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 = (0 : Int))) ,
  (ModPower b e r)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_full coef n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_full coef n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  (int64Array.seg out (0 : Int) (i + 1) (written ++ ((Z.rem (Znth i values (0 : Int)) 1000000007) :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) n)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.undef_full coef n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  (int64Array.seg out (0 : Int) (i + 1) (written ++ ((Z.rem (Znth i values (0 : Int)) 1000000007) :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) n)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.undef_full coef n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
  ** (int64Array.undef_full coef n)
|--
  “ (((Znth i values (0 : Int)) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
  ** (int64Array.undef_full coef n)
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) ,
forall (PreH1 : (k ≠ (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_full coef n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) ,
forall (PreH1 : (k ≠ (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_full coef n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) ,
forall (PreH1 : (k ≠ (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "d" ) )) # Int |->_)
  ** (((coef + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg coef 1 n)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) (d + 1) (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))))
  ** (int64Array.undef_seg coef (d + 1) n)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
|--
  “ ((d + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) (d + 1) (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))))
  ** (int64Array.undef_seg coef (d + 1) n)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ ((((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval)) ”
)

noncomputable def solver_safety_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ ((((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007))) ”
)

noncomputable def solver_safety_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ ((-9223372036854775808) <= ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007))) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ ((((k - 1) + d) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (((k - 1) + d) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((k - 1) + d)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ ((k - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (k - 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (((Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.seg coef (0 : Int) d coefficients)
  ** (int64Array.undef_seg coef d n)
|--
  “ ((d - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d - 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.seg coef (0 : Int) d coefficients)
  ** (int64Array.undef_seg coef d n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ ((1000000007 - 2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (1000000007 - 2)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Int) (coefficients)) = d)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.seg coef (0 : Int) d coefficients)
  ** (int64Array.undef_seg coef d n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  ((( &( "s" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> ((Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007)))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> ((Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007)))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ (((s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ ((s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007)))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ ((s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007)))) ”
)

noncomputable def solver_safety_wit_36_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ ((s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_36_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ ((-9223372036854775808) <= (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007)))) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ (((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ (((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) ”
)

noncomputable def solver_safety_wit_37_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ (((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_37_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ ((-9223372036854775808) <= ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ (((Znth j values (0 : Int)) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ ((i - j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - j)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.seg out (0 : Int) (i + 1) (written ++ (s :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) n)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.seg out (0 : Int) (i + 1) (written ++ (s :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) n)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_full coef n)
|--
  EX written : (List Int),
  “ (k = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (written)) = (0 : Int)) ” &&
  “ (IdentityPrefix values written) ”
  &&  (int64Array.full a n values)
  ** (int64Array.seg out (0 : Int) (0 : Int) written)
  ** (int64Array.undef_seg out (0 : Int) n)
  ** (int64Array.undef_full coef n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ (IdentityPrefix values (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  (IdentityPrefix values (@List.nil Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  (int64Array.seg out (0 : Int) (i + 1) (written ++ ((Z.rem (Znth i values (0 : Int)) 1000000007) :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) n)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full coef n)
|--
  EX written_2 : (List Int),
  “ (k = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (written_2)) = (i + 1)) ” &&
  “ (IdentityPrefix values written_2) ”
  &&  (int64Array.full a n values)
  ** (int64Array.seg out (0 : Int) (i + 1) written_2)
  ** (int64Array.undef_seg out (i + 1) n)
  ** (int64Array.undef_full coef n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  TT && emp 
|--
  “ (IdentityPrefix values (written ++ ((Z.rem (Znth i values (0 : Int)) 1000000007) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((written ++ ((Z.rem (Znth i values (0 : Int)) 1000000007) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  (IdentityPrefix values (written ++ ((Z.rem (Znth i values (0 : Int)) 1000000007) :: (@List.nil Int))))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  (((@Zlength Int) ((written ++ ((Z.rem (Znth i values (0 : Int)) 1000000007) :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) ,
forall (PreH1 : (k ≠ (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  (((coef + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg coef 1 n)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
|--
  EX coefficients : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (coefficients)) = 1) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < 1)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients) ”
  &&  (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.seg coef (0 : Int) 1 coefficients)
  ** (int64Array.undef_seg coef 1 n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coef : Int) ,
forall (PreH1 : (1 <= 9223372036854775807)) (PreH2 : (1 >= (-9223372036854775808))) (PreH3 : (k ≠ (0 : Int))) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  (((coef + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
|--
  EX coefficients : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (coefficients)) = 1) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < 1)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients) ”
  &&  (int64Array.seg coef (0 : Int) 1 coefficients)
)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (d < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Int) (coefficients)) = d)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients)) ,
  (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.seg coef (0 : Int) d coefficients)
  ** (int64Array.undef_seg coef d n)
|--
  EX coefficients_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= d) ” &&
  “ (d < n) ” &&
  “ (((@Zlength Int) (coefficients_2)) = d) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients_2 (0 : Int))) ∧ ((Znth q coefficients_2 (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients_2) ”
  &&  (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.seg coef (0 : Int) d coefficients_2)
  ** (int64Array.undef_seg coef d n)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) (d + 1) (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))))
  ** (int64Array.undef_seg coef (d + 1) n)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
|--
  EX coefficients_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (d + 1)) ” &&
  “ ((d + 1) <= n) ” &&
  “ (((@Zlength Int) (coefficients_2)) = (d + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (d + 1))) -> (((0 : Int) <= (Znth q coefficients_2 (0 : Int))) ∧ ((Znth q coefficients_2 (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients_2) ”
  &&  (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.seg coef (0 : Int) (d + 1) coefficients_2)
  ** (int64Array.undef_seg coef (d + 1) n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  TT && emp 
|--
  “ (CoefficientPrefix k (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (d + 1))) -> (((0 : Int) <= (Znth q (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth q (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))) (0 : Int)) < 1000000007))) ” &&
  “ (((@Zlength Int) ((coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))))) = (d + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (CoefficientPrefix k (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))))

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q < (d + 1))) -> (((0 : Int) <= (Znth q (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth q (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))) (0 : Int)) < 1000000007)))

noncomputable def solver_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (((@Zlength Int) ((coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))))) = (d + 1))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Int) (coefficients)) = d)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients)) ,
  (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.seg coef (0 : Int) d coefficients)
  ** (int64Array.undef_seg coef d n)
|--
  EX coefficients_2 : (List Int), EX written : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (coefficients_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients_2 (0 : Int))) ∧ ((Znth q coefficients_2 (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (written)) = (0 : Int)) ” &&
  “ (ConvolutionPrefix values coefficients_2 written) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients_2)
  ** (int64Array.seg out (0 : Int) (0 : Int) written)
  ** (int64Array.undef_seg out (0 : Int) n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Int) (coefficients)) = d)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients)) ,
  TT && emp 
|--
  “ (ConvolutionPrefix values coefficients (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Int) (coefficients)) = d)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients)) ,
  (ConvolutionPrefix values coefficients (@List.nil Int))

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Int) (coefficients)) = d)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Int) (coefficients)) = d)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients)) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  EX coefficients_2 : (List Int), EX written_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (coefficients_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients_2 (0 : Int))) ∧ ((Znth q coefficients_2 (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (written_2)) = i) ” &&
  “ (ConvolutionPrefix values coefficients_2 written_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1000000007) ” &&
  “ (ConvolutionAccumulator values coefficients_2 i (0 : Int) (0 : Int)) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients_2)
  ** (int64Array.seg out (0 : Int) i written_2)
  ** (int64Array.undef_seg out i n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  TT && emp 
|--
  “ (ConvolutionAccumulator values coefficients i (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  (ConvolutionAccumulator values coefficients i (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  EX coefficients_2 : (List Int), EX written_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (coefficients_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients_2 (0 : Int))) ∧ ((Znth q coefficients_2 (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (written_2)) = i) ” &&
  “ (ConvolutionPrefix values coefficients_2 written_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= (Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007)) ” &&
  “ ((Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007) < 1000000007) ” &&
  “ (ConvolutionAccumulator values coefficients_2 i (j + 1) (Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007)) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients_2)
  ** (int64Array.seg out (0 : Int) i written_2)
  ** (int64Array.undef_seg out i n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  TT && emp 
|--
  “ (ConvolutionAccumulator values coefficients i (j + 1) (Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007)) ” &&
  “ ((Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (ConvolutionAccumulator values coefficients i (j + 1) (Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007))

noncomputable def solver_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  ((Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007) < 1000000007)

noncomputable def solver_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  ((0 : Int) <= (Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007))

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.seg out (0 : Int) (i + 1) (written ++ (s :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) n)
  ** (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
|--
  EX coefficients_2 : (List Int), EX written_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (coefficients_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients_2 (0 : Int))) ∧ ((Znth q coefficients_2 (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (written_2)) = (i + 1)) ” &&
  “ (ConvolutionPrefix values coefficients_2 written_2) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients_2)
  ** (int64Array.seg out (0 : Int) (i + 1) written_2)
  ** (int64Array.undef_seg out (i + 1) n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  TT && emp 
|--
  “ (ConvolutionPrefix values coefficients (written ++ (s :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((written ++ (s :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (ConvolutionPrefix values coefficients (written ++ (s :: (@List.nil Int))))

noncomputable def solver_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (((@Zlength Int) ((written ++ (s :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  (int64Array.full a n values)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
  ** (int64Array.undef_full coef n)
|--
  EX out_spec : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib.Spec  k values out_spec) ” &&
  “ (k = (0 : Int)) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full out n out_spec)
  ** (int64Array.undef_full coef n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib.Spec  (0 : Int) values written) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib.Spec  (0 : Int) values written)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  EX out_spec : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib.Spec  k values out_spec) ” &&
  “ (k ≠ (0 : Int)) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full out n out_spec)
  ** (int64Array.full_shape coef n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  (int64Array.full coef n coefficients)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib.Spec  k values written) ”
  &&  (int64Array.full_shape coef n)
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  (int64Array.full coef n coefficients)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib.Spec  k values written) ”

noncomputable def solver_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  (int64Array.full coef n coefficients)
|--
  (int64Array.full_shape coef n)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  (int64Array.full a n values)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
  ** (int64Array.undef_full coef n)
|--
  “ (i < n) ” &&
  “ (k = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (written)) = i) ” &&
  “ (IdentityPrefix values written) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
  ** (int64Array.undef_full coef n)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  (int64Array.full a n values)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
  ** (int64Array.undef_full coef n)
|--
  “ (i < n) ” &&
  “ (k = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (written)) = i) ” &&
  “ (IdentityPrefix values written) ”
  &&  (((out + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg out (i + 1) n)
  ** (int64Array.full a n values)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_full coef n)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) ,
forall (PreH1 : (k ≠ (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_full coef n)
|--
  “ (k ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (((coef + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg coef 1 n)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.seg coef (0 : Int) d coefficients)
  ** (int64Array.undef_seg coef d n)
|--
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= d) ” &&
  “ (d < n) ” &&
  “ (((@Zlength Int) (coefficients)) = d) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients) ”
  &&  (((coef + ((d - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((d - 1) - (0 : Int)) coefficients (0 : Int))))
  ** (int64Array.missing_i coef (d - 1) (0 : Int) d coefficients)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ ((0 : Int) <= d) ” &&
  “ (d < 1000000007) ” &&
  “ ((0 : Int) <= (1000000007 - 2)) ” &&
  “ ((1000000007 - 2) <= 1000000007) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= d) ” &&
  “ (d < n) ” &&
  “ (((@Zlength Int) (coefficients)) = d) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients) ”
  &&  (int64Array.seg coef (0 : Int) d coefficients)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (int64Array.seg coef (0 : Int) d coefficients)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)
  ** (int64Array.undef_seg coef d n)
|--
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 1000000007) ” &&
  “ (ModPower d (1000000007 - 2) retval) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= d) ” &&
  “ (d < n) ” &&
  “ (((@Zlength Int) (coefficients)) = d) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients) ”
  &&  (((coef + (d * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg coef (d + 1) n)
  ** (int64Array.seg coef (0 : Int) d coefficients)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full out n)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ (j <= i) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (coefficients)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (written)) = i) ” &&
  “ (ConvolutionPrefix values coefficients written) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (i + 1)) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s < 1000000007) ” &&
  “ (ConvolutionAccumulator values coefficients i j s) ”
  &&  (((coef + ((i - j) * sizeof(INT64)))) # Int64 |-> ((Znth (i - j) coefficients (0 : Int))))
  ** (int64Array.missing_i coef (i - j) (0 : Int) n coefficients)
  ** (int64Array.full a n values)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full coef n coefficients)
  ** (int64Array.full a n values)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ (j <= i) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (coefficients)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (written)) = i) ” &&
  “ (ConvolutionPrefix values coefficients written) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (i + 1)) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s < 1000000007) ” &&
  “ (ConvolutionAccumulator values coefficients i j s) ”
  &&  (((a + (j * sizeof(INT64)))) # Int64 |-> ((Znth j values (0 : Int))))
  ** (int64Array.missing_i a j (0 : Int) n values)
  ** (int64Array.full coef n coefficients)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i n)
|--
  “ (j > i) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (coefficients)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (written)) = i) ” &&
  “ (ConvolutionPrefix values coefficients written) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (i + 1)) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s < 1000000007) ” &&
  “ (ConvolutionAccumulator values coefficients i j s) ”
  &&  (((out + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg out (i + 1) n)
  ** (int64Array.full a n values)
  ** (int64Array.full coef n coefficients)
  ** (int64Array.seg out (0 : Int) i written)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_power_safety_wit_1 : power_safety_wit_1 (programVariables := programVariables)
  proof_of_power_safety_wit_2 : power_safety_wit_2 (programVariables := programVariables)
  proof_of_power_safety_wit_3 : power_safety_wit_3 (programVariables := programVariables)
  proof_of_power_safety_wit_4 : power_safety_wit_4 (programVariables := programVariables)
  proof_of_power_safety_wit_5 : power_safety_wit_5 (programVariables := programVariables)
  proof_of_power_safety_wit_6 : power_safety_wit_6 (programVariables := programVariables)
  proof_of_power_safety_wit_7 : power_safety_wit_7 (programVariables := programVariables)
  proof_of_power_safety_wit_8 : power_safety_wit_8 (programVariables := programVariables)
  proof_of_power_safety_wit_9 : power_safety_wit_9 (programVariables := programVariables)
  proof_of_power_safety_wit_10 : power_safety_wit_10 (programVariables := programVariables)
  proof_of_power_safety_wit_11 : power_safety_wit_11 (programVariables := programVariables)
  proof_of_power_safety_wit_12 : power_safety_wit_12 (programVariables := programVariables)
  proof_of_power_safety_wit_13 : power_safety_wit_13 (programVariables := programVariables)
  proof_of_power_safety_wit_14 : power_safety_wit_14 (programVariables := programVariables)
  proof_of_power_safety_wit_15 : power_safety_wit_15 (programVariables := programVariables)
  proof_of_power_safety_wit_16 : power_safety_wit_16 (programVariables := programVariables)
  proof_of_power_safety_wit_17 : power_safety_wit_17 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_safety_wit_40 : solver_safety_wit_40 (programVariables := programVariables)
  proof_of_solver_safety_wit_41 : solver_safety_wit_41 (programVariables := programVariables)
  proof_of_solver_safety_wit_42 : solver_safety_wit_42 (programVariables := programVariables)
  proof_of_solver_safety_wit_43 : solver_safety_wit_43 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_power_entail_wit_1 : power_entail_wit_1 (programVariables := programVariables)
  proof_of_power_entail_wit_2_1 : power_entail_wit_2_1 (programVariables := programVariables)
  proof_of_power_entail_wit_2_2 : power_entail_wit_2_2 (programVariables := programVariables)
  proof_of_power_return_wit_1 : power_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal
