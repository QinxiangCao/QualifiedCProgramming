import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_lib
import AUXLib.MonotonicList

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P083_938E_max_history_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  ((( &( "r" ) )) # Int64 |->_)
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def power_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  ((( &( "r" ) )) # Int64 |-> (1))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ ((b ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def power_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  ((( &( "r" ) )) # Int64 |-> (1))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def power_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def power_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (((r * b_2) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def power_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ ((r * b_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (r * b_2)) ”

noncomputable def power_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def power_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 1000000007)))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (((b_2 * b_2) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def power_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 1000000007)))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ ((b_2 * b_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (b_2 * b_2)) ”

noncomputable def power_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 1000000007)))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def power_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (((b_2 * b_2) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def power_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ ((b_2 * b_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (b_2 * b_2)) ”

noncomputable def power_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def power_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> ((Z.rem (b_2 * b_2) 1000000007)))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 1000000007)))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def power_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "b" ) )) # Int64 |-> ((Z.rem (b_2 * b_2) 1000000007)))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "e" ) )) # Int64 |-> (e_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def power_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  (PowerLoopState b e 1 (Z.rem b 1000000007) e)

noncomputable def power_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  ((Z.rem b 1000000007) < 1000000007)

noncomputable def power_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  ((0 : Int) <= (Z.rem b 1000000007))

noncomputable def power_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  (PowerLoopState b e (Z.rem (r * b_2) 1000000007) (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1))

noncomputable def power_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.shiftr e_2 1) <= e)

noncomputable def power_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr e_2 1))

noncomputable def power_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.rem (r * b_2) 1000000007) < 1000000007)

noncomputable def power_entail_wit_2_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem (r * b_2) 1000000007))

noncomputable def power_entail_wit_2_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.rem (b_2 * b_2) 1000000007) < 1000000007)

noncomputable def power_entail_wit_2_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007))

noncomputable def power_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  (PowerLoopState b e r (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1))

noncomputable def power_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((Z.shiftr e_2 1) <= e)

noncomputable def power_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr e_2 1))

noncomputable def power_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((Z.rem (b_2 * b_2) 1000000007) < 1000000007)

noncomputable def power_entail_wit_2_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007))

noncomputable def power_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 = (0 : Int))) ,
  (ModPower b e r)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (l1)) = n)) (PreH5 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH6 : (Permutation values l1)) (PreH7 : ( AUXLib.mono_nondec  l1)) ,
  ((( &( "fact" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n l1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (l1)) = n)) (PreH5 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH6 : (Permutation values l1)) (PreH7 : ( AUXLib.mono_nondec  l1)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "fact" ) )) # Int64 |-> (1))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n l1)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fact" ) )) # Int64 |-> ((Z.rem (fact * i) 1000000007)))
  ** (intArray.full a n l1)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fact" ) )) # Int64 |-> ((Z.rem (fact * i) 1000000007)))
  ** (intArray.full a n l1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** (intArray.full a n l1)
|--
  “ (((fact * i) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** (intArray.full a n l1)
|--
  “ ((fact * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (fact * i)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** (intArray.full a n l1)
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** (intArray.full a n l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "total" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** (intArray.full a n l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) = (Znth i l1 (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation values l1)) (PreH9 : ( AUXLib.mono_nondec  l1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (i <= j)) (PreH13 : (j <= n)) (PreH14 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH15 : ((0 : Int) <= fact)) (PreH16 : (fact < 1000000007)) (PreH17 : (FactorialModState (n + 1) fact)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total < 1000000007)) (PreH20 : (GroupBoundary l1 i)) (PreH21 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) = (Znth i l1 (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation values l1)) (PreH9 : ( AUXLib.mono_nondec  l1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (i <= j)) (PreH13 : (j <= n)) (PreH14 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH15 : ((0 : Int) <= fact)) (PreH16 : (fact < 1000000007)) (PreH17 : (FactorialModState (n + 1) fact)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total < 1000000007)) (PreH20 : (GroupBoundary l1 i)) (PreH21 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation values l1)) (PreH9 : ( AUXLib.mono_nondec  l1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (i <= j)) (PreH13 : (j <= n)) (PreH14 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH15 : ((0 : Int) <= fact)) (PreH16 : (fact < 1000000007)) (PreH17 : (FactorialModState (n + 1) fact)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total < 1000000007)) (PreH20 : (GroupBoundary l1 i)) (PreH21 : (ContribPrefixSum l1 i total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full a n l1)
|--
  “ False ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (l1)) = n)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values l1)) (PreH10 : ( AUXLib.mono_nondec  l1)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i <= j)) (PreH14 : (j <= n)) (PreH15 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH16 : ((0 : Int) <= fact)) (PreH17 : (fact < 1000000007)) (PreH18 : (FactorialModState (n + 1) fact)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total < 1000000007)) (PreH21 : (GroupBoundary l1 i)) (PreH22 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ False ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (l1)) = n)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values l1)) (PreH10 : ( AUXLib.mono_nondec  l1)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i <= j)) (PreH14 : (j <= n)) (PreH15 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH16 : ((0 : Int) <= fact)) (PreH17 : (fact < 1000000007)) (PreH18 : (FactorialModState (n + 1) fact)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total < 1000000007)) (PreH21 : (GroupBoundary l1 i)) (PreH22 : (ContribPrefixSum l1 i total)) ,
  ((( &( "g" ) )) # Int64 |->_)
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((n - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - i)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((((Z.rem fact 1000000007) * retval) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((Z.rem fact 1000000007) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem fact 1000000007) * retval)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((Z.rem fact 1000000007) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem fact 1000000007) * retval)) ”
)

noncomputable def solver_safety_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((Z.rem fact 1000000007) * retval) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_16_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((-9223372036854775808) <= ((Z.rem fact 1000000007) * retval)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (l1)) = n)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values l1)) (PreH10 : ( AUXLib.mono_nondec  l1)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i <= j)) (PreH14 : (j <= n)) (PreH15 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH16 : ((0 : Int) <= fact)) (PreH17 : (fact < 1000000007)) (PreH18 : (FactorialModState (n + 1) fact)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total < 1000000007)) (PreH21 : (GroupBoundary l1 i)) (PreH22 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((fact ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (l1)) = n)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values l1)) (PreH10 : ( AUXLib.mono_nondec  l1)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i <= j)) (PreH14 : (j <= n)) (PreH15 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH16 : ((0 : Int) <= fact)) (PreH17 : (fact < 1000000007)) (PreH18 : (FactorialModState (n + 1) fact)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total < 1000000007)) (PreH21 : (GroupBoundary l1 i)) (PreH22 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (l1)) = n)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values l1)) (PreH10 : ( AUXLib.mono_nondec  l1)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i <= j)) (PreH14 : (j <= n)) (PreH15 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH16 : ((0 : Int) <= fact)) (PreH17 : (fact < 1000000007)) (PreH18 : (FactorialModState (n + 1) fact)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total < 1000000007)) (PreH21 : (GroupBoundary l1 i)) (PreH22 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((1000000007 - 2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (1000000007 - 2)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (l1)) = n)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values l1)) (PreH10 : ( AUXLib.mono_nondec  l1)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i <= j)) (PreH14 : (j <= n)) (PreH15 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH16 : ((0 : Int) <= fact)) (PreH17 : (fact < 1000000007)) (PreH18 : (FactorialModState (n + 1) fact)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total < 1000000007)) (PreH21 : (GroupBoundary l1 i)) (PreH22 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((n - i) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (l1)) = n)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values l1)) (PreH10 : ( AUXLib.mono_nondec  l1)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i <= j)) (PreH14 : (j <= n)) (PreH15 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH16 : ((0 : Int) <= fact)) (PreH17 : (fact < 1000000007)) (PreH18 : (FactorialModState (n + 1) fact)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total < 1000000007)) (PreH21 : (GroupBoundary l1 i)) (PreH22 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (l1)) = n)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values l1)) (PreH10 : ( AUXLib.mono_nondec  l1)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i <= j)) (PreH14 : (j <= n)) (PreH15 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH16 : ((0 : Int) <= fact)) (PreH17 : (fact < 1000000007)) (PreH18 : (FactorialModState (n + 1) fact)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total < 1000000007)) (PreH21 : (GroupBoundary l1 i)) (PreH22 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (l1)) = n)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values l1)) (PreH10 : ( AUXLib.mono_nondec  l1)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i <= j)) (PreH14 : (j <= n)) (PreH15 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH16 : ((0 : Int) <= fact)) (PreH17 : (fact < 1000000007)) (PreH18 : (FactorialModState (n + 1) fact)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total < 1000000007)) (PreH21 : (GroupBoundary l1 i)) (PreH22 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((j - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - i)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))) ”
)

noncomputable def solver_safety_wit_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_27_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((-9223372036854775808) <= (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) ”
)

noncomputable def solver_safety_wit_28_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_28_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007))) ”
)

noncomputable def solver_safety_wit_30_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_30_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((-9223372036854775808) <= ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007))) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((Znth i l1 (0 : Int)) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((j - i) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "cnt" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "share" ) )) # Int64 |-> ((Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (1000000007 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1000000007) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007)))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation values l1)) (PreH9 : ( AUXLib.mono_nondec  l1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (i <= j)) (PreH13 : (j <= n)) (PreH14 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH15 : ((0 : Int) <= fact)) (PreH16 : (fact < 1000000007)) (PreH17 : (FactorialModState (n + 1) fact)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total < 1000000007)) (PreH20 : (GroupBoundary l1 i)) (PreH21 : (ContribPrefixSum l1 i total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full a n l1)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation values l1)) (PreH9 : ( AUXLib.mono_nondec  l1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (i <= j)) (PreH13 : (j <= n)) (PreH14 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH15 : ((0 : Int) <= fact)) (PreH16 : (fact < 1000000007)) (PreH17 : (FactorialModState (n + 1) fact)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total < 1000000007)) (PreH20 : (GroupBoundary l1 i)) (PreH21 : (ContribPrefixSum l1 i total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full a n l1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> ((j - 1)))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007)))
|--
  “ (((j - 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((j - 1) + 1)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> ((j - 1)))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation values l1)) (PreH9 : ( AUXLib.mono_nondec  l1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (i <= j)) (PreH13 : (j <= n)) (PreH14 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH15 : ((0 : Int) <= fact)) (PreH16 : (fact < 1000000007)) (PreH17 : (FactorialModState (n + 1) fact)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total < 1000000007)) (PreH20 : (GroupBoundary l1 i)) (PreH21 : (ContribPrefixSum l1 i total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> ((j - 1)))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full a n l1)
|--
  “ (((j - 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((j - 1) + 1)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation values l1)) (PreH9 : ( AUXLib.mono_nondec  l1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (i <= j)) (PreH13 : (j <= n)) (PreH14 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH15 : ((0 : Int) <= fact)) (PreH16 : (fact < 1000000007)) (PreH17 : (FactorialModState (n + 1) fact)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total < 1000000007)) (PreH20 : (GroupBoundary l1 i)) (PreH21 : (ContribPrefixSum l1 i total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> ((j - 1)))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full a n l1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  (intArray.full a n l1)
|--
  EX l1_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (l1_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1_2 (0 : Int))) ∧ ((Znth q l1_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values l1_2) ” &&
  “ ( AUXLib.mono_nondec  l1_2) ”
  &&  (intArray.full a n l1_2)
) ∨
(
forall (values : (List Int)) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  (((@Zlength Int) (l1)) = n)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (l1)) = n)) (PreH5 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH6 : (Permutation values l1)) (PreH7 : ( AUXLib.mono_nondec  l1)) ,
  (intArray.full a n l1)
|--
  EX l1_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (l1_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1_2 (0 : Int))) ∧ ((Znth q l1_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values l1_2) ” &&
  “ ( AUXLib.mono_nondec  l1_2) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (n + 1)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < 1000000007) ” &&
  “ (FactorialModState 2 1) ”
  &&  (intArray.full a n l1_2)
) ∨
(
forall (values : (List Int)) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (l1)) = n)) (PreH5 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH6 : (Permutation values l1)) (PreH7 : ( AUXLib.mono_nondec  l1)) ,
  TT && emp 
|--
  “ (FactorialModState 2 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (l1)) = n)) (PreH5 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH6 : (Permutation values l1)) (PreH7 : ( AUXLib.mono_nondec  l1)) ,
  (FactorialModState 2 1)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  (intArray.full a n l1)
|--
  EX l1_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (l1_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1_2 (0 : Int))) ∧ ((Znth q l1_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values l1_2) ” &&
  “ ( AUXLib.mono_nondec  l1_2) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (Z.rem (fact * i) 1000000007)) ” &&
  “ ((Z.rem (fact * i) 1000000007) < 1000000007) ” &&
  “ (FactorialModState (i + 1) (Z.rem (fact * i) 1000000007)) ”
  &&  (intArray.full a n l1_2)
) ∨
(
forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  TT && emp 
|--
  “ (FactorialModState (i + 1) (Z.rem (fact * i) 1000000007)) ” &&
  “ ((Z.rem (fact * i) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (fact * i) 1000000007)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  (FactorialModState (i + 1) (Z.rem (fact * i) 1000000007))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  ((Z.rem (fact * i) 1000000007) < 1000000007)

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  ((0 : Int) <= (Z.rem (fact * i) 1000000007))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  (intArray.full a n l1)
|--
  EX l1_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (l1_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1_2 (0 : Int))) ∧ ((Znth q l1_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values l1_2) ” &&
  “ ( AUXLib.mono_nondec  l1_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= fact) ” &&
  “ (fact < 1000000007) ” &&
  “ (FactorialModState (n + 1) fact) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1000000007) ” &&
  “ (GroupBoundary l1_2 (0 : Int)) ” &&
  “ (ContribPrefixSum l1_2 (0 : Int) (0 : Int)) ”
  &&  (intArray.full a n l1_2)
) ∨
(
forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  TT && emp 
|--
  “ (ContribPrefixSum l1 (0 : Int) (0 : Int)) ” &&
  “ (GroupBoundary l1 (0 : Int)) ” &&
  “ (FactorialModState (n + 1) fact) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  (ContribPrefixSum l1 (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  (GroupBoundary l1 (0 : Int))

noncomputable def solver_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : (2 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState i fact)) ,
  (FactorialModState (n + 1) fact)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState (n + 1) fact)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total < 1000000007)) (PreH16 : (GroupBoundary l1 i)) (PreH17 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
|--
  EX l1_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (l1_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1_2 (0 : Int))) ∧ ((Znth q l1_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values l1_2) ” &&
  “ ( AUXLib.mono_nondec  l1_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ forall (q : Int), (((i <= q) ∧ (q < i)) -> ((Znth q l1_2 (0 : Int)) = (Znth i l1_2 (0 : Int)))) ” &&
  “ ((0 : Int) <= fact) ” &&
  “ (fact < 1000000007) ” &&
  “ (FactorialModState (n + 1) fact) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total < 1000000007) ” &&
  “ (GroupBoundary l1_2 i) ” &&
  “ (ContribPrefixSum l1_2 i total) ”
  &&  (intArray.full a n l1_2)
) ∨
(
forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState (n + 1) fact)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total < 1000000007)) (PreH16 : (GroupBoundary l1 i)) (PreH17 : (ContribPrefixSum l1 i total)) ,
  TT && emp 
|--
  “ forall (q : Int), (((i <= q) ∧ (q < i)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState (n + 1) fact)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total < 1000000007)) (PreH16 : (GroupBoundary l1 i)) (PreH17 : (ContribPrefixSum l1 i total)) ,
  forall (q : Int), (((i <= q) ∧ (q < i)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) = (Znth i l1 (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation values l1)) (PreH9 : ( AUXLib.mono_nondec  l1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (i <= j)) (PreH13 : (j <= n)) (PreH14 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH15 : ((0 : Int) <= fact)) (PreH16 : (fact < 1000000007)) (PreH17 : (FactorialModState (n + 1) fact)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total < 1000000007)) (PreH20 : (GroupBoundary l1 i)) (PreH21 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
|--
  EX l1_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (l1_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1_2 (0 : Int))) ∧ ((Znth q l1_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values l1_2) ” &&
  “ ( AUXLib.mono_nondec  l1_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ forall (q : Int), (((i <= q) ∧ (q < (j + 1))) -> ((Znth q l1_2 (0 : Int)) = (Znth i l1_2 (0 : Int)))) ” &&
  “ ((0 : Int) <= fact) ” &&
  “ (fact < 1000000007) ” &&
  “ (FactorialModState (n + 1) fact) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total < 1000000007) ” &&
  “ (GroupBoundary l1_2 i) ” &&
  “ (ContribPrefixSum l1_2 i total) ”
  &&  (intArray.full a n l1_2)

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
|--
  EX l1_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (l1_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1_2 (0 : Int))) ∧ ((Znth q l1_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values l1_2) ” &&
  “ ( AUXLib.mono_nondec  l1_2) ” &&
  “ ((0 : Int) <= ((j - 1) + 1)) ” &&
  “ (((j - 1) + 1) <= n) ” &&
  “ ((0 : Int) <= fact) ” &&
  “ (fact < 1000000007) ” &&
  “ (FactorialModState (n + 1) fact) ” &&
  “ ((0 : Int) <= (Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007)) ” &&
  “ ((Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007) < 1000000007) ” &&
  “ (GroupBoundary l1_2 ((j - 1) + 1)) ” &&
  “ (ContribPrefixSum l1_2 ((j - 1) + 1) (Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007)) ”
  &&  (intArray.full a n l1_2)
) ∨
(
forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  TT && emp 
|--
  “ (ContribPrefixSum l1 ((j - 1) + 1) (Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007)) ” &&
  “ (GroupBoundary l1 ((j - 1) + 1)) ” &&
  “ ((Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (ContribPrefixSum l1 ((j - 1) + 1) (Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007))

noncomputable def solver_entail_wit_7_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (GroupBoundary l1 ((j - 1) + 1))

noncomputable def solver_entail_wit_7_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  ((Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007) < 1000000007)

noncomputable def solver_entail_wit_7_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  ((0 : Int) <= (Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007))

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation values l1)) (PreH9 : ( AUXLib.mono_nondec  l1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (i <= j)) (PreH13 : (j <= n)) (PreH14 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH15 : ((0 : Int) <= fact)) (PreH16 : (fact < 1000000007)) (PreH17 : (FactorialModState (n + 1) fact)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total < 1000000007)) (PreH20 : (GroupBoundary l1 i)) (PreH21 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
|--
  EX l1_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (l1_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1_2 (0 : Int))) ∧ ((Znth q l1_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values l1_2) ” &&
  “ ( AUXLib.mono_nondec  l1_2) ” &&
  “ ((0 : Int) <= ((j - 1) + 1)) ” &&
  “ (((j - 1) + 1) <= n) ” &&
  “ ((0 : Int) <= fact) ” &&
  “ (fact < 1000000007) ” &&
  “ (FactorialModState (n + 1) fact) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total < 1000000007) ” &&
  “ (GroupBoundary l1_2 ((j - 1) + 1)) ” &&
  “ (ContribPrefixSum l1_2 ((j - 1) + 1) total) ”
  &&  (intArray.full a n l1_2)
) ∨
(
forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation values l1)) (PreH9 : ( AUXLib.mono_nondec  l1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (i <= j)) (PreH13 : (j <= n)) (PreH14 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH15 : ((0 : Int) <= fact)) (PreH16 : (fact < 1000000007)) (PreH17 : (FactorialModState (n + 1) fact)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total < 1000000007)) (PreH20 : (GroupBoundary l1 i)) (PreH21 : (ContribPrefixSum l1 i total)) ,
  TT && emp 
|--
  “ (ContribPrefixSum l1 ((j - 1) + 1) total) ” &&
  “ (GroupBoundary l1 ((j - 1) + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation values l1)) (PreH9 : ( AUXLib.mono_nondec  l1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (i <= j)) (PreH13 : (j <= n)) (PreH14 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH15 : ((0 : Int) <= fact)) (PreH16 : (fact < 1000000007)) (PreH17 : (FactorialModState (n + 1) fact)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total < 1000000007)) (PreH20 : (GroupBoundary l1 i)) (PreH21 : (ContribPrefixSum l1 i total)) ,
  (ContribPrefixSum l1 ((j - 1) + 1) total)

noncomputable def solver_entail_wit_7_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation values l1)) (PreH9 : ( AUXLib.mono_nondec  l1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (i <= j)) (PreH13 : (j <= n)) (PreH14 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH15 : ((0 : Int) <= fact)) (PreH16 : (fact < 1000000007)) (PreH17 : (FactorialModState (n + 1) fact)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total < 1000000007)) (PreH20 : (GroupBoundary l1 i)) (PreH21 : (ContribPrefixSum l1 i total)) ,
  (GroupBoundary l1 ((j - 1) + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState (n + 1) fact)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total < 1000000007)) (PreH16 : (GroupBoundary l1 i)) (PreH17 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
|--
  EX a_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_lib.Spec  values total) ” &&
  “ (Permutation values a_after) ”
  &&  (intArray.full a n a_after)
) ∨
(
forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState (n + 1) fact)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total < 1000000007)) (PreH16 : (GroupBoundary l1 i)) (PreH17 : (ContribPrefixSum l1 i total)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_lib.Spec  values total) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= fact)) (PreH12 : (fact < 1000000007)) (PreH13 : (FactorialModState (n + 1) fact)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total < 1000000007)) (PreH16 : (GroupBoundary l1 i)) (PreH17 : (ContribPrefixSum l1 i total)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_lib.Spec  values total)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  (intArray.full a n values)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (intArray.full a n values)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= j)) (PreH12 : (j <= n)) (PreH13 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH14 : ((0 : Int) <= fact)) (PreH15 : (fact < 1000000007)) (PreH16 : (FactorialModState (n + 1) fact)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total < 1000000007)) (PreH19 : (GroupBoundary l1 i)) (PreH20 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
|--
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (l1)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values l1) ” &&
  “ ( AUXLib.mono_nondec  l1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= n) ” &&
  “ forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int)))) ” &&
  “ ((0 : Int) <= fact) ” &&
  “ (fact < 1000000007) ” &&
  “ (FactorialModState (n + 1) fact) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total < 1000000007) ” &&
  “ (GroupBoundary l1 i) ” &&
  “ (ContribPrefixSum l1 i total) ”
  &&  (((a + (j * sizeof(INT)))) # Int |-> ((Znth j l1 (0 : Int))))
  ** (intArray.missing_i a j (0 : Int) n l1)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (l1)) = n)) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation values l1)) (PreH8 : ( AUXLib.mono_nondec  l1)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= j)) (PreH12 : (j <= n)) (PreH13 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH14 : ((0 : Int) <= fact)) (PreH15 : (fact < 1000000007)) (PreH16 : (FactorialModState (n + 1) fact)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total < 1000000007)) (PreH19 : (GroupBoundary l1 i)) (PreH20 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
|--
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (l1)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values l1) ” &&
  “ ( AUXLib.mono_nondec  l1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= n) ” &&
  “ forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int)))) ” &&
  “ ((0 : Int) <= fact) ” &&
  “ (fact < 1000000007) ” &&
  “ (FactorialModState (n + 1) fact) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total < 1000000007) ” &&
  “ (GroupBoundary l1 i) ” &&
  “ (ContribPrefixSum l1 i total) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l1 (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l1)

noncomputable def solver_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (l1)) = n)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values l1)) (PreH10 : ( AUXLib.mono_nondec  l1)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i <= j)) (PreH14 : (j <= n)) (PreH15 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH16 : ((0 : Int) <= fact)) (PreH17 : (fact < 1000000007)) (PreH18 : (FactorialModState (n + 1) fact)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total < 1000000007)) (PreH21 : (GroupBoundary l1 i)) (PreH22 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((Z.rem (n - i) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (n - i) 1000000007)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (total <= 9223372036854775807)) (PreH2 : (fact <= 9223372036854775807)) (PreH3 : ((n - i) <= 9223372036854775807)) (PreH4 : (total >= (-9223372036854775808))) (PreH5 : (fact >= (-9223372036854775808))) (PreH6 : ((n - i) >= (-9223372036854775808))) (PreH7 : (j <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (j < n)) (PreH14 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH15 : (j < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 1000000)) (PreH18 : (n = ((@Zlength Int) (values)))) (PreH19 : (((@Zlength Int) (l1)) = n)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH21 : (Permutation values l1)) (PreH22 : ( AUXLib.mono_nondec  l1)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (i <= j)) (PreH26 : (j <= n)) (PreH27 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH28 : ((0 : Int) <= fact)) (PreH29 : (fact < 1000000007)) (PreH30 : (FactorialModState (n + 1) fact)) (PreH31 : ((0 : Int) <= total)) (PreH32 : (total < 1000000007)) (PreH33 : (GroupBoundary l1 i)) (PreH34 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((0 : Int) <= (Z.rem (n - i) 1000000007)) ” &&
  “ ((Z.rem (n - i) 1000000007) < 1000000007) ”
)

noncomputable def solver_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (total <= 9223372036854775807)) (PreH2 : (fact <= 9223372036854775807)) (PreH3 : ((n - i) <= 9223372036854775807)) (PreH4 : (total >= (-9223372036854775808))) (PreH5 : (fact >= (-9223372036854775808))) (PreH6 : ((n - i) >= (-9223372036854775808))) (PreH7 : (j <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (j < n)) (PreH14 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH15 : (j < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 1000000)) (PreH18 : (n = ((@Zlength Int) (values)))) (PreH19 : (((@Zlength Int) (l1)) = n)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH21 : (Permutation values l1)) (PreH22 : ( AUXLib.mono_nondec  l1)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (i <= j)) (PreH26 : (j <= n)) (PreH27 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH28 : ((0 : Int) <= fact)) (PreH29 : (fact < 1000000007)) (PreH30 : (FactorialModState (n + 1) fact)) (PreH31 : ((0 : Int) <= total)) (PreH32 : (total < 1000000007)) (PreH33 : (GroupBoundary l1 i)) (PreH34 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((0 : Int) <= (Z.rem (n - i) 1000000007)) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (total <= 9223372036854775807)) (PreH2 : (fact <= 9223372036854775807)) (PreH3 : ((n - i) <= 9223372036854775807)) (PreH4 : (total >= (-9223372036854775808))) (PreH5 : (fact >= (-9223372036854775808))) (PreH6 : ((n - i) >= (-9223372036854775808))) (PreH7 : (j <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (j < n)) (PreH14 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH15 : (j < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 1000000)) (PreH18 : (n = ((@Zlength Int) (values)))) (PreH19 : (((@Zlength Int) (l1)) = n)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH21 : (Permutation values l1)) (PreH22 : ( AUXLib.mono_nondec  l1)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (i <= j)) (PreH26 : (j <= n)) (PreH27 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH28 : ((0 : Int) <= fact)) (PreH29 : (fact < 1000000007)) (PreH30 : (FactorialModState (n + 1) fact)) (PreH31 : ((0 : Int) <= total)) (PreH32 : (total < 1000000007)) (PreH33 : (GroupBoundary l1 i)) (PreH34 : (ContribPrefixSum l1 i total)) ,
  ((( &( "share" ) )) # Int64 |->_)
  ** ((( &( "g" ) )) # Int64 |-> ((n - i)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "fact" ) )) # Int64 |-> (fact))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((Z.rem (n - i) 1000000007) < 1000000007) ”

noncomputable def solver_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (l1)) = n)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values l1)) (PreH10 : ( AUXLib.mono_nondec  l1)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i <= j)) (PreH14 : (j <= n)) (PreH15 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH16 : ((0 : Int) <= fact)) (PreH17 : (fact < 1000000007)) (PreH18 : (FactorialModState (n + 1) fact)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total < 1000000007)) (PreH21 : (GroupBoundary l1 i)) (PreH22 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
|--
  “ ((0 : Int) <= (Z.rem (n - i) 1000000007)) ” &&
  “ ((Z.rem (n - i) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (1000000007 - 2)) ” &&
  “ ((1000000007 - 2) <= 1000000007) ” &&
  “ (j < n) ” &&
  “ ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (l1)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values l1) ” &&
  “ ( AUXLib.mono_nondec  l1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= n) ” &&
  “ forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int)))) ” &&
  “ ((0 : Int) <= fact) ” &&
  “ (fact < 1000000007) ” &&
  “ (FactorialModState (n + 1) fact) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total < 1000000007) ” &&
  “ (GroupBoundary l1 i) ” &&
  “ (ContribPrefixSum l1 i total) ”
  &&  (intArray.full a n l1)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_4_pure (programVariables := programVariables) -> solver_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (l1 : (List Int)) (i : Int) (j : Int) (fact : Int) (total : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval)) (PreH4 : (j < n)) (PreH5 : ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (l1)) = n)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values l1)) (PreH13 : ( AUXLib.mono_nondec  l1)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= n)) (PreH18 : forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int))))) (PreH19 : ((0 : Int) <= fact)) (PreH20 : (fact < 1000000007)) (PreH21 : (FactorialModState (n + 1) fact)) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total < 1000000007)) (PreH24 : (GroupBoundary l1 i)) (PreH25 : (ContribPrefixSum l1 i total)) ,
  (intArray.full a n l1)
|--
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 1000000007) ” &&
  “ (ModPower (Z.rem (n - i) 1000000007) (1000000007 - 2) retval) ” &&
  “ (j < n) ” &&
  “ ((Znth j l1 (0 : Int)) ≠ (Znth i l1 (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (l1)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q l1 (0 : Int))) ∧ ((Znth q l1 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values l1) ” &&
  “ ( AUXLib.mono_nondec  l1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= n) ” &&
  “ forall (q : Int), (((i <= q) ∧ (q < j)) -> ((Znth q l1 (0 : Int)) = (Znth i l1 (0 : Int)))) ” &&
  “ ((0 : Int) <= fact) ” &&
  “ (fact < 1000000007) ” &&
  “ (FactorialModState (n + 1) fact) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total < 1000000007) ” &&
  “ (GroupBoundary l1 i) ” &&
  “ (ContribPrefixSum l1 i total) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l1 (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l1)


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
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_safety_wit_40 : solver_safety_wit_40 (programVariables := programVariables)
  proof_of_solver_safety_wit_41 : solver_safety_wit_41 (programVariables := programVariables)
  proof_of_solver_safety_wit_42 : solver_safety_wit_42 (programVariables := programVariables)
  proof_of_solver_safety_wit_43 : solver_safety_wit_43 (programVariables := programVariables)
  proof_of_solver_safety_wit_44 : solver_safety_wit_44 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_power_entail_wit_1 : power_entail_wit_1 (programVariables := programVariables)
  proof_of_power_entail_wit_2_1 : power_entail_wit_2_1 (programVariables := programVariables)
  proof_of_power_entail_wit_2_2 : power_entail_wit_2_2 (programVariables := programVariables)
  proof_of_power_return_wit_1 : power_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal
